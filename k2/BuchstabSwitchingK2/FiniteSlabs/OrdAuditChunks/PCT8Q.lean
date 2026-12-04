import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PCT8Q_S0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

namespace BuchstabSwitchingK2.FiniteSlabs
namespace PCT8Q

/-- The tilted packed support-count states at the checkpoints dominate `rosserSupportCount`. -/
theorem ok_0 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 0 P_0 :=
  PackedCount.packedCountOK_init (by decide) (by decide) (by decide) init_ok
theorem ok_37 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 37 P_37 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_37 ok_0
theorem ok_38 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 38 P_38 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_38 ok_37
theorem ok_39 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 39 P_39 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_39 ok_38
theorem ok_40 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 40 P_40 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_40 ok_39
theorem ok_41 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 41 P_41 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_41 ok_40
theorem ok_42 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 42 P_42 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_42 ok_41
theorem ok_43 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 43 P_43 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_43 ok_42
theorem ok_44 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 44 P_44 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_44 ok_43
theorem ok_45 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 45 P_45 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_45 ok_44
theorem ok_46 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 46 P_46 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_46 ok_45
theorem ok_47 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 47 P_47 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_47 ok_46
theorem ok_48 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 48 P_48 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_48 ok_47
theorem ok_49 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 49 P_49 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_49 ok_48
theorem ok_50 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 50 P_50 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_50 ok_49
theorem ok_51 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 51 P_51 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_51 ok_50
theorem ok_52 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 52 P_52 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_52 ok_51
theorem ok_53 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 53 P_53 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_53 ok_52
theorem ok_54 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 54 P_54 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_54 ok_53
theorem ok_55 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 55 P_55 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_55 ok_54
theorem ok_56 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 56 P_56 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_56 ok_55
theorem ok_57 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 57 P_57 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_57 ok_56
theorem ok_58 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 58 P_58 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_58 ok_57
theorem ok_59 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 59 P_59 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_59 ok_58
theorem ok_60 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 60 P_60 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_60 ok_59
theorem ok_61 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 61 P_61 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_61 ok_60
theorem ok_62 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 62 P_62 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_62 ok_61
theorem ok_63 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 63 P_63 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_63 ok_62
theorem ok_64 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 64 P_64 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_64 ok_63
theorem ok_65 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 65 P_65 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_65 ok_64
theorem ok_66 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 66 P_66 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_66 ok_65
theorem ok_67 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 67 P_67 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_67 ok_66
theorem ok_68 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 68 P_68 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_68 ok_67
theorem ok_69 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 69 P_69 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_69 ok_68
theorem ok_70 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 70 P_70 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_70 ok_69
theorem ok_71 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 71 P_71 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_71 ok_70
theorem ok_72 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 72 P_72 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_72 ok_71
theorem ok_73 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 73 P_73 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_73 ok_72
theorem ok_74 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 74 P_74 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_74 ok_73
theorem ok_75 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 75 P_75 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_75 ok_74
theorem ok_76 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 76 P_76 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_76 ok_75
theorem ok_77 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 77 P_77 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_77 ok_76
theorem ok_78 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 78 P_78 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_78 ok_77
theorem ok_79 : PackedCount.PackedCountOK (bins18For 8) 104 458 0 64 1 1 8 79 P_79 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_79 ok_78

end PCT8Q
end BuchstabSwitchingK2.FiniteSlabs
