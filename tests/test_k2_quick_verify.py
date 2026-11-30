"""Regression coverage for report citations and proof-isolation checks."""

import importlib.util
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch


SCRIPT = Path(__file__).resolve().parents[1] / "k2/scripts/quick_verify.py"
SPEC = importlib.util.spec_from_file_location("k2_quick_verify", SCRIPT)
VERIFIER = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(VERIFIER)


class ReportCitationTests(unittest.TestCase):
    def run_audit(self, relative_path, text):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            target = root / relative_path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(text, encoding="utf-8")
            with patch.object(VERIFIER, "ROOT", root):
                return VERIFIER.verify_naming_and_isolation_hygiene()

    def test_report_can_cite_external_project(self):
        result = self.run_audit(
            "reproduction-reports/example.md",
            "Reference: https://example.org/goldbach-proof\n",
        )
        self.assertIn("PASS", result[0])

    def test_production_source_still_rejects_legacy_name(self):
        with self.assertRaisesRegex(AssertionError, "Forbidden keyword"):
            self.run_audit("BuchstabSwitchingK2/Example.lean", "-- goldbach\n")

    def test_report_still_rejects_unproved_symbols(self):
        with self.assertRaisesRegex(AssertionError, "Conjecture/unproved symbol"):
            self.run_audit(
                "reproduction-reports/example.md", "BeyondSqrtBridgeK2\n"
            )

    def test_nested_folder_does_not_exempt_production_content(self):
        with self.assertRaisesRegex(AssertionError, "Forbidden keyword"):
            self.run_audit(
                "scripts/reproduction-reports/example.md", "goldbach\n"
            )


if __name__ == "__main__":
    unittest.main()
