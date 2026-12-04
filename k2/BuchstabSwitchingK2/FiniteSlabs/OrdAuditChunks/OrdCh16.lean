import BuchstabSwitchingK2.FiniteSlabs.GlobalAuditCerts
import BuchstabSwitchingK2.FiniteSlabs.OrdDpFast
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PGT4
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PCT4
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PGT2
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PCT2
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PGT1Lo
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PCT1Lo

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace OrdCh16Internal

def rem_0 : List FiniteCellCert := chunk16.certs
def sl_0 : List FiniteCellCert := rem_0.take 1
def rem_1 : List FiniteCellCert := rem_0.drop 1
def sl_1 : List FiniteCellCert := rem_1.take 1
def rem_2 : List FiniteCellCert := rem_1.drop 1
def sl_2 : List FiniteCellCert := rem_2.take 1
def rem_3 : List FiniteCellCert := rem_2.drop 1
def sl_3 : List FiniteCellCert := rem_3.take 1
def rem_4 : List FiniteCellCert := rem_3.drop 1
def sl_4 : List FiniteCellCert := rem_4.take 1
def rem_5 : List FiniteCellCert := rem_4.drop 1
def sl_5 : List FiniteCellCert := rem_5.take 1
def rem_6 : List FiniteCellCert := rem_5.drop 1
def sl_6 : List FiniteCellCert := rem_6.take 1
def rem_7 : List FiniteCellCert := rem_6.drop 1
def sl_7 : List FiniteCellCert := rem_7.take 1
def rem_8 : List FiniteCellCert := rem_7.drop 1
def sl_8 : List FiniteCellCert := rem_8.take 1
def rem_9 : List FiniteCellCert := rem_8.drop 1
def sl_9 : List FiniteCellCert := rem_9.take 1
def rem_10 : List FiniteCellCert := rem_9.drop 1
def sl_10 : List FiniteCellCert := rem_10.take 1
def rem_11 : List FiniteCellCert := rem_10.drop 1
def sl_11 : List FiniteCellCert := rem_11.take 1
def rem_12 : List FiniteCellCert := rem_11.drop 1
def sl_12 : List FiniteCellCert := rem_12.take 1
def rem_13 : List FiniteCellCert := rem_12.drop 1
def sl_13 : List FiniteCellCert := rem_13.take 1
def rem_14 : List FiniteCellCert := rem_13.drop 1
def sl_14 : List FiniteCellCert := rem_14.take 1
def rem_15 : List FiniteCellCert := rem_14.drop 1
def sl_15 : List FiniteCellCert := rem_15.take 1
def rem_16 : List FiniteCellCert := rem_15.drop 1
def sl_16 : List FiniteCellCert := rem_16.take 1
def rem_17 : List FiniteCellCert := rem_16.drop 1
def sl_17 : List FiniteCellCert := rem_17.take 1
def rem_18 : List FiniteCellCert := rem_17.drop 1
def sl_18 : List FiniteCellCert := rem_18.take 2
def rem_19 : List FiniteCellCert := rem_18.drop 2
def sl_19 : List FiniteCellCert := rem_19.take 1
def rem_20 : List FiniteCellCert := rem_19.drop 1
def sl_20 : List FiniteCellCert := rem_20.take 1
def rem_21 : List FiniteCellCert := rem_20.drop 1
def sl_21 : List FiniteCellCert := rem_21.take 1
def rem_22 : List FiniteCellCert := rem_21.drop 1
def sl_22 : List FiniteCellCert := rem_22.take 2
def rem_23 : List FiniteCellCert := rem_22.drop 2
def sl_23 : List FiniteCellCert := rem_23.take 1
def rem_24 : List FiniteCellCert := rem_23.drop 1
def sl_24 : List FiniteCellCert := rem_24.take 1
def rem_25 : List FiniteCellCert := rem_24.drop 1
def sl_25 : List FiniteCellCert := rem_25.take 2
def rem_26 : List FiniteCellCert := rem_25.drop 2
def sl_26 : List FiniteCellCert := rem_26.take 1
def rem_27 : List FiniteCellCert := rem_26.drop 1
def sl_27 : List FiniteCellCert := rem_27.take 1
def rem_28 : List FiniteCellCert := rem_27.drop 1
def sl_28 : List FiniteCellCert := rem_28.take 2
def rem_29 : List FiniteCellCert := rem_28.drop 2
def sl_29 : List FiniteCellCert := rem_29.take 1
def rem_30 : List FiniteCellCert := rem_29.drop 1
def sl_30 : List FiniteCellCert := rem_30.take 1
def rem_31 : List FiniteCellCert := rem_30.drop 1
def sl_31 : List FiniteCellCert := rem_31.take 1
def rem_32 : List FiniteCellCert := rem_31.drop 1
def sl_32 : List FiniteCellCert := rem_32.take 2
def rem_33 : List FiniteCellCert := rem_32.drop 2
def sl_33 : List FiniteCellCert := rem_33.take 1
def rem_34 : List FiniteCellCert := rem_33.drop 1
def sl_34 : List FiniteCellCert := rem_34.take 1
def rem_35 : List FiniteCellCert := rem_34.drop 1
def sl_35 : List FiniteCellCert := rem_35.take 1
def rem_36 : List FiniteCellCert := rem_35.drop 1
def sl_36 : List FiniteCellCert := rem_36.take 1
def rem_37 : List FiniteCellCert := rem_36.drop 1
def sl_37 : List FiniteCellCert := rem_37.take 1
def rem_38 : List FiniteCellCert := rem_37.drop 1
def sl_38 : List FiniteCellCert := rem_38.take 1
def rem_39 : List FiniteCellCert := rem_38.drop 1
def sl_39 : List FiniteCellCert := rem_39.take 1
def rem_40 : List FiniteCellCert := rem_39.drop 1
def sl_40 : List FiniteCellCert := rem_40.take 1
def rem_41 : List FiniteCellCert := rem_40.drop 1
def sl_41 : List FiniteCellCert := rem_41.take 1
def rem_42 : List FiniteCellCert := rem_41.drop 1
def sl_42 : List FiniteCellCert := rem_42.take 1
def rem_43 : List FiniteCellCert := rem_42.drop 1
def sl_43 : List FiniteCellCert := rem_43.take 1
def rem_44 : List FiniteCellCert := rem_43.drop 1
def sl_44 : List FiniteCellCert := rem_44.take 1
def rem_45 : List FiniteCellCert := rem_44.drop 1
def sl_45 : List FiniteCellCert := rem_45.take 1
def rem_46 : List FiniteCellCert := rem_45.drop 1
def sl_46 : List FiniteCellCert := rem_46.take 1
def rem_47 : List FiniteCellCert := rem_46.drop 1
def sl_47 : List FiniteCellCert := rem_47.take 1
def rem_48 : List FiniteCellCert := rem_47.drop 1
def sl_48 : List FiniteCellCert := rem_48.take 1
def rem_49 : List FiniteCellCert := rem_48.drop 1
def sl_49 : List FiniteCellCert := rem_49.take 1
def rem_50 : List FiniteCellCert := rem_49.drop 1
def sl_50 : List FiniteCellCert := rem_50.take 1
def rem_51 : List FiniteCellCert := rem_50.drop 1
def sl_51 : List FiniteCellCert := rem_51.take 1
def rem_52 : List FiniteCellCert := rem_51.drop 1
def sl_52 : List FiniteCellCert := rem_52.take 1
def rem_53 : List FiniteCellCert := rem_52.drop 1
def sl_53 : List FiniteCellCert := rem_53.take 1
def rem_54 : List FiniteCellCert := rem_53.drop 1
def sl_54 : List FiniteCellCert := rem_54.take 1
def rem_55 : List FiniteCellCert := rem_54.drop 1
def sl_55 : List FiniteCellCert := rem_55.take 1
def rem_56 : List FiniteCellCert := rem_55.drop 1
def sl_56 : List FiniteCellCert := rem_56.take 1
def rem_57 : List FiniteCellCert := rem_56.drop 1
def sl_57 : List FiniteCellCert := rem_57.take 1
def rem_58 : List FiniteCellCert := rem_57.drop 1
def sl_58 : List FiniteCellCert := rem_58.take 1
def rem_59 : List FiniteCellCert := rem_58.drop 1
def sl_59 : List FiniteCellCert := rem_59.take 1
def rem_60 : List FiniteCellCert := rem_59.drop 1
def sl_60 : List FiniteCellCert := rem_60.take 1
def rem_61 : List FiniteCellCert := rem_60.drop 1
def sl_61 : List FiniteCellCert := rem_61.take 1
def rem_62 : List FiniteCellCert := rem_61.drop 1
def sl_62 : List FiniteCellCert := rem_62.take 1
def rem_63 : List FiniteCellCert := rem_62.drop 1
def sl_63 : List FiniteCellCert := rem_63.take 1
def rem_64 : List FiniteCellCert := rem_63.drop 1
def sl_64 : List FiniteCellCert := rem_64.take 1
def rem_65 : List FiniteCellCert := rem_64.drop 1
def sl_65 : List FiniteCellCert := rem_65.take 1
def rem_66 : List FiniteCellCert := rem_65.drop 1
def sl_66 : List FiniteCellCert := rem_66.take 1
def rem_67 : List FiniteCellCert := rem_66.drop 1
def sl_67 : List FiniteCellCert := rem_67.take 1
def rem_68 : List FiniteCellCert := rem_67.drop 1
def sl_68 : List FiniteCellCert := rem_68.take 1
def rem_69 : List FiniteCellCert := rem_68.drop 1
def sl_69 : List FiniteCellCert := rem_69.take 1
def rem_70 : List FiniteCellCert := rem_69.drop 1
def sl_70 : List FiniteCellCert := rem_70.take 1
def rem_71 : List FiniteCellCert := rem_70.drop 1
def sl_71 : List FiniteCellCert := rem_71.take 1
def rem_72 : List FiniteCellCert := rem_71.drop 1
def sl_72 : List FiniteCellCert := rem_72.take 1
def rem_73 : List FiniteCellCert := rem_72.drop 1
def sl_73 : List FiniteCellCert := rem_73.take 1
def rem_74 : List FiniteCellCert := rem_73.drop 1
def sl_74 : List FiniteCellCert := rem_74.take 1
def rem_75 : List FiniteCellCert := rem_74.drop 1
def sl_75 : List FiniteCellCert := rem_75.take 1
def rem_76 : List FiniteCellCert := rem_75.drop 1
def sl_76 : List FiniteCellCert := rem_76.take 1
def rem_77 : List FiniteCellCert := rem_76.drop 1
def sl_77 : List FiniteCellCert := rem_77.take 1
def rem_78 : List FiniteCellCert := rem_77.drop 1
def sl_78 : List FiniteCellCert := rem_78.take 1
def rem_79 : List FiniteCellCert := rem_78.drop 1
def sl_79 : List FiniteCellCert := rem_79.take 1
def rem_80 : List FiniteCellCert := rem_79.drop 1
def sl_80 : List FiniteCellCert := rem_80.take 1
def rem_81 : List FiniteCellCert := rem_80.drop 1
def sl_81 : List FiniteCellCert := rem_81.take 1
def rem_82 : List FiniteCellCert := rem_81.drop 1
def sl_82 : List FiniteCellCert := rem_82.take 1
def rem_83 : List FiniteCellCert := rem_82.drop 1
def sl_83 : List FiniteCellCert := rem_83.take 1
def rem_84 : List FiniteCellCert := rem_83.drop 1
def sl_84 : List FiniteCellCert := rem_84.take 1
def rem_85 : List FiniteCellCert := rem_84.drop 1
theorem rem_85_nil : rem_85 = [] := by decide +kernel

def keys_0 : List (Nat × Nat) := [(109, 172)]
theorem cov_0 : sl_0.all (fun c => keys_0.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_0 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk16.dpTab 216 746 96 108 PGT4.bins 480 0 256 1 1 PCT4.bins 4 745 WeightMode.linear sl_0 109 PGT4.P_109 PCT4.P_109 keys_0 = true := by decide +kernel
theorem ok_0 : ∀ c ∈ sl_0, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT4.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT4.bins_ok (by decide) noPruned_ch16 109 PGT4.P_109 PCT4.P_109 keys_0 PGT4.ok_109 PCT4.ok_109 sw_0 c hc (List.all_eq_true.mp cov_0 c hc)

def keys_1 : List (Nat × Nat) := [(110, 173)]
theorem cov_1 : sl_1.all (fun c => keys_1.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_1 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk16.dpTab 216 746 96 108 PGT4.bins 480 0 256 1 1 PCT4.bins 4 745 WeightMode.linear sl_1 110 PGT4.P_110 PCT4.P_110 keys_1 = true := by decide +kernel
theorem ok_1 : ∀ c ∈ sl_1, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT4.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT4.bins_ok (by decide) noPruned_ch16 110 PGT4.P_110 PCT4.P_110 keys_1 PGT4.ok_110 PCT4.ok_110 sw_1 c hc (List.all_eq_true.mp cov_1 c hc)

def keys_2 : List (Nat × Nat) := [(111, 174)]
theorem cov_2 : sl_2.all (fun c => keys_2.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_2 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk16.dpTab 216 746 96 108 PGT4.bins 480 0 256 1 1 PCT4.bins 4 745 WeightMode.linear sl_2 111 PGT4.P_111 PCT4.P_111 keys_2 = true := by decide +kernel
theorem ok_2 : ∀ c ∈ sl_2, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT4.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT4.bins_ok (by decide) noPruned_ch16 111 PGT4.P_111 PCT4.P_111 keys_2 PGT4.ok_111 PCT4.ok_111 sw_2 c hc (List.all_eq_true.mp cov_2 c hc)

def keys_3 : List (Nat × Nat) := [(112, 175)]
theorem cov_3 : sl_3.all (fun c => keys_3.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_3 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk16.dpTab 216 746 96 108 PGT4.bins 480 0 256 1 1 PCT4.bins 4 745 WeightMode.linear sl_3 112 PGT4.P_112 PCT4.P_112 keys_3 = true := by decide +kernel
theorem ok_3 : ∀ c ∈ sl_3, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT4.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT4.bins_ok (by decide) noPruned_ch16 112 PGT4.P_112 PCT4.P_112 keys_3 PGT4.ok_112 PCT4.ok_112 sw_3 c hc (List.all_eq_true.mp cov_3 c hc)

def keys_4 : List (Nat × Nat) := [(113, 176)]
theorem cov_4 : sl_4.all (fun c => keys_4.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_4 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk16.dpTab 216 746 96 108 PGT4.bins 480 0 256 1 1 PCT4.bins 4 745 WeightMode.linear sl_4 113 PGT4.P_113 PCT4.P_113 keys_4 = true := by decide +kernel
theorem ok_4 : ∀ c ∈ sl_4, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT4.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT4.bins_ok (by decide) noPruned_ch16 113 PGT4.P_113 PCT4.P_113 keys_4 PGT4.ok_113 PCT4.ok_113 sw_4 c hc (List.all_eq_true.mp cov_4 c hc)

def keys_5 : List (Nat × Nat) := [(114, 177)]
theorem cov_5 : sl_5.all (fun c => keys_5.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_5 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk16.dpTab 216 746 96 108 PGT4.bins 480 0 256 1 1 PCT4.bins 4 745 WeightMode.linear sl_5 114 PGT4.P_114 PCT4.P_114 keys_5 = true := by decide +kernel
theorem ok_5 : ∀ c ∈ sl_5, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT4.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT4.bins_ok (by decide) noPruned_ch16 114 PGT4.P_114 PCT4.P_114 keys_5 PGT4.ok_114 PCT4.ok_114 sw_5 c hc (List.all_eq_true.mp cov_5 c hc)

def keys_6 : List (Nat × Nat) := [(115, 178)]
theorem cov_6 : sl_6.all (fun c => keys_6.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_6 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk16.dpTab 216 746 96 108 PGT4.bins 480 0 256 1 1 PCT4.bins 4 745 WeightMode.linear sl_6 115 PGT4.P_115 PCT4.P_115 keys_6 = true := by decide +kernel
theorem ok_6 : ∀ c ∈ sl_6, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT4.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT4.bins_ok (by decide) noPruned_ch16 115 PGT4.P_115 PCT4.P_115 keys_6 PGT4.ok_115 PCT4.ok_115 sw_6 c hc (List.all_eq_true.mp cov_6 c hc)

def keys_7 : List (Nat × Nat) := [(116, 179)]
theorem cov_7 : sl_7.all (fun c => keys_7.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_7 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk16.dpTab 216 746 96 108 PGT4.bins 480 0 256 1 1 PCT4.bins 4 745 WeightMode.linear sl_7 116 PGT4.P_116 PCT4.P_116 keys_7 = true := by decide +kernel
theorem ok_7 : ∀ c ∈ sl_7, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT4.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT4.bins_ok (by decide) noPruned_ch16 116 PGT4.P_116 PCT4.P_116 keys_7 PGT4.ok_116 PCT4.ok_116 sw_7 c hc (List.all_eq_true.mp cov_7 c hc)

def keys_8 : List (Nat × Nat) := [(117, 180)]
theorem cov_8 : sl_8.all (fun c => keys_8.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_8 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk16.dpTab 216 746 96 108 PGT4.bins 480 0 256 1 1 PCT4.bins 4 745 WeightMode.linear sl_8 117 PGT4.P_117 PCT4.P_117 keys_8 = true := by decide +kernel
theorem ok_8 : ∀ c ∈ sl_8, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT4.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT4.bins_ok (by decide) noPruned_ch16 117 PGT4.P_117 PCT4.P_117 keys_8 PGT4.ok_117 PCT4.ok_117 sw_8 c hc (List.all_eq_true.mp cov_8 c hc)

def keys_9 : List (Nat × Nat) := [(118, 181)]
theorem cov_9 : sl_9.all (fun c => keys_9.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_9 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk16.dpTab 216 746 96 108 PGT4.bins 480 0 256 1 1 PCT4.bins 4 745 WeightMode.linear sl_9 118 PGT4.P_118 PCT4.P_118 keys_9 = true := by decide +kernel
theorem ok_9 : ∀ c ∈ sl_9, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT4.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT4.bins_ok (by decide) noPruned_ch16 118 PGT4.P_118 PCT4.P_118 keys_9 PGT4.ok_118 PCT4.ok_118 sw_9 c hc (List.all_eq_true.mp cov_9 c hc)

def keys_10 : List (Nat × Nat) := [(119, 182)]
theorem cov_10 : sl_10.all (fun c => keys_10.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_10 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk16.dpTab 216 746 96 108 PGT4.bins 480 0 256 1 1 PCT4.bins 4 745 WeightMode.linear sl_10 119 PGT4.P_119 PCT4.P_119 keys_10 = true := by decide +kernel
theorem ok_10 : ∀ c ∈ sl_10, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT4.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT4.bins_ok (by decide) noPruned_ch16 119 PGT4.P_119 PCT4.P_119 keys_10 PGT4.ok_119 PCT4.ok_119 sw_10 c hc (List.all_eq_true.mp cov_10 c hc)

def keys_11 : List (Nat × Nat) := [(120, 183)]
theorem cov_11 : sl_11.all (fun c => keys_11.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_11 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk16.dpTab 216 746 96 108 PGT4.bins 480 0 256 1 1 PCT4.bins 4 745 WeightMode.linear sl_11 120 PGT4.P_120 PCT4.P_120 keys_11 = true := by decide +kernel
theorem ok_11 : ∀ c ∈ sl_11, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT4.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT4.bins_ok (by decide) noPruned_ch16 120 PGT4.P_120 PCT4.P_120 keys_11 PGT4.ok_120 PCT4.ok_120 sw_11 c hc (List.all_eq_true.mp cov_11 c hc)

def keys_12 : List (Nat × Nat) := [(122, 184)]
theorem cov_12 : sl_12.all (fun c => keys_12.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_12 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk16.dpTab 216 746 96 108 PGT4.bins 480 0 256 1 1 PCT4.bins 4 745 WeightMode.linear sl_12 122 PGT4.P_122 PCT4.P_122 keys_12 = true := by decide +kernel
theorem ok_12 : ∀ c ∈ sl_12, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT4.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT4.bins_ok (by decide) noPruned_ch16 122 PGT4.P_122 PCT4.P_122 keys_12 PGT4.ok_122 PCT4.ok_122 sw_12 c hc (List.all_eq_true.mp cov_12 c hc)

def keys_13 : List (Nat × Nat) := [(124, 185)]
theorem cov_13 : sl_13.all (fun c => keys_13.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_13 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk16.dpTab 216 746 96 108 PGT4.bins 480 0 256 1 1 PCT4.bins 4 745 WeightMode.linear sl_13 124 PGT4.P_124 PCT4.P_124 keys_13 = true := by decide +kernel
theorem ok_13 : ∀ c ∈ sl_13, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT4.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT4.bins_ok (by decide) noPruned_ch16 124 PGT4.P_124 PCT4.P_124 keys_13 PGT4.ok_124 PCT4.ok_124 sw_13 c hc (List.all_eq_true.mp cov_13 c hc)

def keys_14 : List (Nat × Nat) := [(126, 186)]
theorem cov_14 : sl_14.all (fun c => keys_14.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_14 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk16.dpTab 216 746 96 108 PGT4.bins 480 0 256 1 1 PCT4.bins 4 745 WeightMode.linear sl_14 126 PGT4.P_126 PCT4.P_126 keys_14 = true := by decide +kernel
theorem ok_14 : ∀ c ∈ sl_14, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT4.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT4.bins_ok (by decide) noPruned_ch16 126 PGT4.P_126 PCT4.P_126 keys_14 PGT4.ok_126 PCT4.ok_126 sw_14 c hc (List.all_eq_true.mp cov_14 c hc)

def keys_15 : List (Nat × Nat) := [(128, 187)]
theorem cov_15 : sl_15.all (fun c => keys_15.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_15 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk16.dpTab 216 746 96 108 PGT4.bins 480 0 256 1 1 PCT4.bins 4 745 WeightMode.linear sl_15 128 PGT4.P_128 PCT4.P_128 keys_15 = true := by decide +kernel
theorem ok_15 : ∀ c ∈ sl_15, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT4.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT4.bins_ok (by decide) noPruned_ch16 128 PGT4.P_128 PCT4.P_128 keys_15 PGT4.ok_128 PCT4.ok_128 sw_15 c hc (List.all_eq_true.mp cov_15 c hc)

def keys_16 : List (Nat × Nat) := [(130, 188)]
theorem cov_16 : sl_16.all (fun c => keys_16.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_16 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk16.dpTab 216 746 96 108 PGT4.bins 480 0 256 1 1 PCT4.bins 4 745 WeightMode.linear sl_16 130 PGT4.P_130 PCT4.P_130 keys_16 = true := by decide +kernel
theorem ok_16 : ∀ c ∈ sl_16, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT4.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT4.bins_ok (by decide) noPruned_ch16 130 PGT4.P_130 PCT4.P_130 keys_16 PGT4.ok_130 PCT4.ok_130 sw_16 c hc (List.all_eq_true.mp cov_16 c hc)

def keys_17 : List (Nat × Nat) := [(132, 189)]
theorem cov_17 : sl_17.all (fun c => keys_17.any (fun k => cellMatchesKey 4 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_17 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid4 chunk16.dpTab 216 746 96 108 PGT4.bins 480 0 256 1 1 PCT4.bins 4 745 WeightMode.linear sl_17 132 PGT4.P_132 PCT4.P_132 keys_17 = true := by decide +kernel
theorem ok_17 : ∀ c ∈ sl_17, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT4.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT4.bins_ok (by decide) noPruned_ch16 132 PGT4.P_132 PCT4.P_132 keys_17 PGT4.ok_132 PCT4.ok_132 sw_17 c hc (List.all_eq_true.mp cov_17 c hc)

def keys_18 : List (Nat × Nat) := [(67, 190)]
theorem cov_18 : sl_18.all (fun c => keys_18.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_18 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_18 67 PGT2.P_67 PCT2.P_67 keys_18 = true := by decide +kernel
theorem ok_18 : ∀ c ∈ sl_18, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 67 PGT2.P_67 PCT2.P_67 keys_18 PGT2.ok_67 PCT2.ok_67 sw_18 c hc (List.all_eq_true.mp cov_18 c hc)

def keys_19 : List (Nat × Nat) := [(68, 191)]
theorem cov_19 : sl_19.all (fun c => keys_19.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_19 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_19 68 PGT2.P_68 PCT2.P_68 keys_19 = true := by decide +kernel
theorem ok_19 : ∀ c ∈ sl_19, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 68 PGT2.P_68 PCT2.P_68 keys_19 PGT2.ok_68 PCT2.ok_68 sw_19 c hc (List.all_eq_true.mp cov_19 c hc)

def keys_20 : List (Nat × Nat) := [(69, 192)]
theorem cov_20 : sl_20.all (fun c => keys_20.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_20 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_20 69 PGT2.P_69 PCT2.P_69 keys_20 = true := by decide +kernel
theorem ok_20 : ∀ c ∈ sl_20, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 69 PGT2.P_69 PCT2.P_69 keys_20 PGT2.ok_69 PCT2.ok_69 sw_20 c hc (List.all_eq_true.mp cov_20 c hc)

def keys_21 : List (Nat × Nat) := [(70, 193)]
theorem cov_21 : sl_21.all (fun c => keys_21.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_21 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_21 70 PGT2.P_70 PCT2.P_70 keys_21 = true := by decide +kernel
theorem ok_21 : ∀ c ∈ sl_21, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 70 PGT2.P_70 PCT2.P_70 keys_21 PGT2.ok_70 PCT2.ok_70 sw_21 c hc (List.all_eq_true.mp cov_21 c hc)

def keys_22 : List (Nat × Nat) := [(71, 194)]
theorem cov_22 : sl_22.all (fun c => keys_22.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_22 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_22 71 PGT2.P_71 PCT2.P_71 keys_22 = true := by decide +kernel
theorem ok_22 : ∀ c ∈ sl_22, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 71 PGT2.P_71 PCT2.P_71 keys_22 PGT2.ok_71 PCT2.ok_71 sw_22 c hc (List.all_eq_true.mp cov_22 c hc)

def keys_23 : List (Nat × Nat) := [(72, 195)]
theorem cov_23 : sl_23.all (fun c => keys_23.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_23 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_23 72 PGT2.P_72 PCT2.P_72 keys_23 = true := by decide +kernel
theorem ok_23 : ∀ c ∈ sl_23, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 72 PGT2.P_72 PCT2.P_72 keys_23 PGT2.ok_72 PCT2.ok_72 sw_23 c hc (List.all_eq_true.mp cov_23 c hc)

def keys_24 : List (Nat × Nat) := [(73, 196)]
theorem cov_24 : sl_24.all (fun c => keys_24.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_24 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_24 73 PGT2.P_73 PCT2.P_73 keys_24 = true := by decide +kernel
theorem ok_24 : ∀ c ∈ sl_24, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 73 PGT2.P_73 PCT2.P_73 keys_24 PGT2.ok_73 PCT2.ok_73 sw_24 c hc (List.all_eq_true.mp cov_24 c hc)

def keys_25 : List (Nat × Nat) := [(74, 197)]
theorem cov_25 : sl_25.all (fun c => keys_25.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_25 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_25 74 PGT2.P_74 PCT2.P_74 keys_25 = true := by decide +kernel
theorem ok_25 : ∀ c ∈ sl_25, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 74 PGT2.P_74 PCT2.P_74 keys_25 PGT2.ok_74 PCT2.ok_74 sw_25 c hc (List.all_eq_true.mp cov_25 c hc)

def keys_26 : List (Nat × Nat) := [(75, 198)]
theorem cov_26 : sl_26.all (fun c => keys_26.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_26 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_26 75 PGT2.P_75 PCT2.P_75 keys_26 = true := by decide +kernel
theorem ok_26 : ∀ c ∈ sl_26, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 75 PGT2.P_75 PCT2.P_75 keys_26 PGT2.ok_75 PCT2.ok_75 sw_26 c hc (List.all_eq_true.mp cov_26 c hc)

def keys_27 : List (Nat × Nat) := [(76, 199)]
theorem cov_27 : sl_27.all (fun c => keys_27.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_27 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_27 76 PGT2.P_76 PCT2.P_76 keys_27 = true := by decide +kernel
theorem ok_27 : ∀ c ∈ sl_27, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 76 PGT2.P_76 PCT2.P_76 keys_27 PGT2.ok_76 PCT2.ok_76 sw_27 c hc (List.all_eq_true.mp cov_27 c hc)

def keys_28 : List (Nat × Nat) := [(77, 200)]
theorem cov_28 : sl_28.all (fun c => keys_28.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_28 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_28 77 PGT2.P_77 PCT2.P_77 keys_28 = true := by decide +kernel
theorem ok_28 : ∀ c ∈ sl_28, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 77 PGT2.P_77 PCT2.P_77 keys_28 PGT2.ok_77 PCT2.ok_77 sw_28 c hc (List.all_eq_true.mp cov_28 c hc)

def keys_29 : List (Nat × Nat) := [(78, 201)]
theorem cov_29 : sl_29.all (fun c => keys_29.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_29 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_29 78 PGT2.P_78 PCT2.P_78 keys_29 = true := by decide +kernel
theorem ok_29 : ∀ c ∈ sl_29, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 78 PGT2.P_78 PCT2.P_78 keys_29 PGT2.ok_78 PCT2.ok_78 sw_29 c hc (List.all_eq_true.mp cov_29 c hc)

def keys_30 : List (Nat × Nat) := [(79, 202)]
theorem cov_30 : sl_30.all (fun c => keys_30.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_30 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_30 79 PGT2.P_79 PCT2.P_79 keys_30 = true := by decide +kernel
theorem ok_30 : ∀ c ∈ sl_30, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 79 PGT2.P_79 PCT2.P_79 keys_30 PGT2.ok_79 PCT2.ok_79 sw_30 c hc (List.all_eq_true.mp cov_30 c hc)

def keys_31 : List (Nat × Nat) := [(80, 203)]
theorem cov_31 : sl_31.all (fun c => keys_31.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_31 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_31 80 PGT2.P_80 PCT2.P_80 keys_31 = true := by decide +kernel
theorem ok_31 : ∀ c ∈ sl_31, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 80 PGT2.P_80 PCT2.P_80 keys_31 PGT2.ok_80 PCT2.ok_80 sw_31 c hc (List.all_eq_true.mp cov_31 c hc)

def keys_32 : List (Nat × Nat) := [(81, 204)]
theorem cov_32 : sl_32.all (fun c => keys_32.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_32 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_32 81 PGT2.P_81 PCT2.P_81 keys_32 = true := by decide +kernel
theorem ok_32 : ∀ c ∈ sl_32, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 81 PGT2.P_81 PCT2.P_81 keys_32 PGT2.ok_81 PCT2.ok_81 sw_32 c hc (List.all_eq_true.mp cov_32 c hc)

def keys_33 : List (Nat × Nat) := [(82, 205)]
theorem cov_33 : sl_33.all (fun c => keys_33.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_33 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_33 82 PGT2.P_82 PCT2.P_82 keys_33 = true := by decide +kernel
theorem ok_33 : ∀ c ∈ sl_33, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 82 PGT2.P_82 PCT2.P_82 keys_33 PGT2.ok_82 PCT2.ok_82 sw_33 c hc (List.all_eq_true.mp cov_33 c hc)

def keys_34 : List (Nat × Nat) := [(84, 206)]
theorem cov_34 : sl_34.all (fun c => keys_34.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_34 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_34 84 PGT2.P_84 PCT2.P_84 keys_34 = true := by decide +kernel
theorem ok_34 : ∀ c ∈ sl_34, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 84 PGT2.P_84 PCT2.P_84 keys_34 PGT2.ok_84 PCT2.ok_84 sw_34 c hc (List.all_eq_true.mp cov_34 c hc)

def keys_35 : List (Nat × Nat) := [(85, 207)]
theorem cov_35 : sl_35.all (fun c => keys_35.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_35 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_35 85 PGT2.P_85 PCT2.P_85 keys_35 = true := by decide +kernel
theorem ok_35 : ∀ c ∈ sl_35, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 85 PGT2.P_85 PCT2.P_85 keys_35 PGT2.ok_85 PCT2.ok_85 sw_35 c hc (List.all_eq_true.mp cov_35 c hc)

def keys_36 : List (Nat × Nat) := [(87, 208)]
theorem cov_36 : sl_36.all (fun c => keys_36.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_36 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_36 87 PGT2.P_87 PCT2.P_87 keys_36 = true := by decide +kernel
theorem ok_36 : ∀ c ∈ sl_36, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 87 PGT2.P_87 PCT2.P_87 keys_36 PGT2.ok_87 PCT2.ok_87 sw_36 c hc (List.all_eq_true.mp cov_36 c hc)

def keys_37 : List (Nat × Nat) := [(88, 209)]
theorem cov_37 : sl_37.all (fun c => keys_37.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_37 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_37 88 PGT2.P_88 PCT2.P_88 keys_37 = true := by decide +kernel
theorem ok_37 : ∀ c ∈ sl_37, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 88 PGT2.P_88 PCT2.P_88 keys_37 PGT2.ok_88 PCT2.ok_88 sw_37 c hc (List.all_eq_true.mp cov_37 c hc)

def keys_38 : List (Nat × Nat) := [(90, 210)]
theorem cov_38 : sl_38.all (fun c => keys_38.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_38 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_38 90 PGT2.P_90 PCT2.P_90 keys_38 = true := by decide +kernel
theorem ok_38 : ∀ c ∈ sl_38, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 90 PGT2.P_90 PCT2.P_90 keys_38 PGT2.ok_90 PCT2.ok_90 sw_38 c hc (List.all_eq_true.mp cov_38 c hc)

def keys_39 : List (Nat × Nat) := [(91, 211)]
theorem cov_39 : sl_39.all (fun c => keys_39.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_39 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_39 91 PGT2.P_91 PCT2.P_91 keys_39 = true := by decide +kernel
theorem ok_39 : ∀ c ∈ sl_39, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 91 PGT2.P_91 PCT2.P_91 keys_39 PGT2.ok_91 PCT2.ok_91 sw_39 c hc (List.all_eq_true.mp cov_39 c hc)

def keys_40 : List (Nat × Nat) := [(93, 212)]
theorem cov_40 : sl_40.all (fun c => keys_40.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_40 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_40 93 PGT2.P_93 PCT2.P_93 keys_40 = true := by decide +kernel
theorem ok_40 : ∀ c ∈ sl_40, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 93 PGT2.P_93 PCT2.P_93 keys_40 PGT2.ok_93 PCT2.ok_93 sw_40 c hc (List.all_eq_true.mp cov_40 c hc)

def keys_41 : List (Nat × Nat) := [(94, 213)]
theorem cov_41 : sl_41.all (fun c => keys_41.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_41 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_41 94 PGT2.P_94 PCT2.P_94 keys_41 = true := by decide +kernel
theorem ok_41 : ∀ c ∈ sl_41, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 94 PGT2.P_94 PCT2.P_94 keys_41 PGT2.ok_94 PCT2.ok_94 sw_41 c hc (List.all_eq_true.mp cov_41 c hc)

def keys_42 : List (Nat × Nat) := [(96, 214)]
theorem cov_42 : sl_42.all (fun c => keys_42.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_42 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_42 96 PGT2.P_96 PCT2.P_96 keys_42 = true := by decide +kernel
theorem ok_42 : ∀ c ∈ sl_42, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 96 PGT2.P_96 PCT2.P_96 keys_42 PGT2.ok_96 PCT2.ok_96 sw_42 c hc (List.all_eq_true.mp cov_42 c hc)

def keys_43 : List (Nat × Nat) := [(97, 215)]
theorem cov_43 : sl_43.all (fun c => keys_43.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_43 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_43 97 PGT2.P_97 PCT2.P_97 keys_43 = true := by decide +kernel
theorem ok_43 : ∀ c ∈ sl_43, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 97 PGT2.P_97 PCT2.P_97 keys_43 PGT2.ok_97 PCT2.ok_97 sw_43 c hc (List.all_eq_true.mp cov_43 c hc)

def keys_44 : List (Nat × Nat) := [(99, 216)]
theorem cov_44 : sl_44.all (fun c => keys_44.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_44 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_44 99 PGT2.P_99 PCT2.P_99 keys_44 = true := by decide +kernel
theorem ok_44 : ∀ c ∈ sl_44, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 99 PGT2.P_99 PCT2.P_99 keys_44 PGT2.ok_99 PCT2.ok_99 sw_44 c hc (List.all_eq_true.mp cov_44 c hc)

def keys_45 : List (Nat × Nat) := [(100, 217)]
theorem cov_45 : sl_45.all (fun c => keys_45.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_45 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_45 100 PGT2.P_100 PCT2.P_100 keys_45 = true := by decide +kernel
theorem ok_45 : ∀ c ∈ sl_45, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 100 PGT2.P_100 PCT2.P_100 keys_45 PGT2.ok_100 PCT2.ok_100 sw_45 c hc (List.all_eq_true.mp cov_45 c hc)

def keys_46 : List (Nat × Nat) := [(102, 218)]
theorem cov_46 : sl_46.all (fun c => keys_46.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_46 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_46 102 PGT2.P_102 PCT2.P_102 keys_46 = true := by decide +kernel
theorem ok_46 : ∀ c ∈ sl_46, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 102 PGT2.P_102 PCT2.P_102 keys_46 PGT2.ok_102 PCT2.ok_102 sw_46 c hc (List.all_eq_true.mp cov_46 c hc)

def keys_47 : List (Nat × Nat) := [(104, 219)]
theorem cov_47 : sl_47.all (fun c => keys_47.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_47 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_47 104 PGT2.P_104 PCT2.P_104 keys_47 = true := by decide +kernel
theorem ok_47 : ∀ c ∈ sl_47, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 104 PGT2.P_104 PCT2.P_104 keys_47 PGT2.ok_104 PCT2.ok_104 sw_47 c hc (List.all_eq_true.mp cov_47 c hc)

def keys_48 : List (Nat × Nat) := [(105, 220)]
theorem cov_48 : sl_48.all (fun c => keys_48.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_48 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_48 105 PGT2.P_105 PCT2.P_105 keys_48 = true := by decide +kernel
theorem ok_48 : ∀ c ∈ sl_48, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 105 PGT2.P_105 PCT2.P_105 keys_48 PGT2.ok_105 PCT2.ok_105 sw_48 c hc (List.all_eq_true.mp cov_48 c hc)

def keys_49 : List (Nat × Nat) := [(107, 221)]
theorem cov_49 : sl_49.all (fun c => keys_49.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_49 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_49 107 PGT2.P_107 PCT2.P_107 keys_49 = true := by decide +kernel
theorem ok_49 : ∀ c ∈ sl_49, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 107 PGT2.P_107 PCT2.P_107 keys_49 PGT2.ok_107 PCT2.ok_107 sw_49 c hc (List.all_eq_true.mp cov_49 c hc)

def keys_50 : List (Nat × Nat) := [(109, 222)]
theorem cov_50 : sl_50.all (fun c => keys_50.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_50 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_50 109 PGT2.P_109 PCT2.P_109 keys_50 = true := by decide +kernel
theorem ok_50 : ∀ c ∈ sl_50, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 109 PGT2.P_109 PCT2.P_109 keys_50 PGT2.ok_109 PCT2.ok_109 sw_50 c hc (List.all_eq_true.mp cov_50 c hc)

def keys_51 : List (Nat × Nat) := [(111, 223)]
theorem cov_51 : sl_51.all (fun c => keys_51.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_51 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_51 111 PGT2.P_111 PCT2.P_111 keys_51 = true := by decide +kernel
theorem ok_51 : ∀ c ∈ sl_51, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 111 PGT2.P_111 PCT2.P_111 keys_51 PGT2.ok_111 PCT2.ok_111 sw_51 c hc (List.all_eq_true.mp cov_51 c hc)

def keys_52 : List (Nat × Nat) := [(113, 224)]
theorem cov_52 : sl_52.all (fun c => keys_52.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_52 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_52 113 PGT2.P_113 PCT2.P_113 keys_52 = true := by decide +kernel
theorem ok_52 : ∀ c ∈ sl_52, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 113 PGT2.P_113 PCT2.P_113 keys_52 PGT2.ok_113 PCT2.ok_113 sw_52 c hc (List.all_eq_true.mp cov_52 c hc)

def keys_53 : List (Nat × Nat) := [(115, 225)]
theorem cov_53 : sl_53.all (fun c => keys_53.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_53 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_53 115 PGT2.P_115 PCT2.P_115 keys_53 = true := by decide +kernel
theorem ok_53 : ∀ c ∈ sl_53, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 115 PGT2.P_115 PCT2.P_115 keys_53 PGT2.ok_115 PCT2.ok_115 sw_53 c hc (List.all_eq_true.mp cov_53 c hc)

def keys_54 : List (Nat × Nat) := [(117, 226)]
theorem cov_54 : sl_54.all (fun c => keys_54.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_54 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_54 117 PGT2.P_117 PCT2.P_117 keys_54 = true := by decide +kernel
theorem ok_54 : ∀ c ∈ sl_54, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 117 PGT2.P_117 PCT2.P_117 keys_54 PGT2.ok_117 PCT2.ok_117 sw_54 c hc (List.all_eq_true.mp cov_54 c hc)

def keys_55 : List (Nat × Nat) := [(119, 227)]
theorem cov_55 : sl_55.all (fun c => keys_55.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_55 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_55 119 PGT2.P_119 PCT2.P_119 keys_55 = true := by decide +kernel
theorem ok_55 : ∀ c ∈ sl_55, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 119 PGT2.P_119 PCT2.P_119 keys_55 PGT2.ok_119 PCT2.ok_119 sw_55 c hc (List.all_eq_true.mp cov_55 c hc)

def keys_56 : List (Nat × Nat) := [(120, 228)]
theorem cov_56 : sl_56.all (fun c => keys_56.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_56 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_56 120 PGT2.P_120 PCT2.P_120 keys_56 = true := by decide +kernel
theorem ok_56 : ∀ c ∈ sl_56, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 120 PGT2.P_120 PCT2.P_120 keys_56 PGT2.ok_120 PCT2.ok_120 sw_56 c hc (List.all_eq_true.mp cov_56 c hc)

def keys_57 : List (Nat × Nat) := [(122, 229)]
theorem cov_57 : sl_57.all (fun c => keys_57.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_57 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_57 122 PGT2.P_122 PCT2.P_122 keys_57 = true := by decide +kernel
theorem ok_57 : ∀ c ∈ sl_57, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 122 PGT2.P_122 PCT2.P_122 keys_57 PGT2.ok_122 PCT2.ok_122 sw_57 c hc (List.all_eq_true.mp cov_57 c hc)

def keys_58 : List (Nat × Nat) := [(124, 230)]
theorem cov_58 : sl_58.all (fun c => keys_58.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_58 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_58 124 PGT2.P_124 PCT2.P_124 keys_58 = true := by decide +kernel
theorem ok_58 : ∀ c ∈ sl_58, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 124 PGT2.P_124 PCT2.P_124 keys_58 PGT2.ok_124 PCT2.ok_124 sw_58 c hc (List.all_eq_true.mp cov_58 c hc)

def keys_59 : List (Nat × Nat) := [(126, 231)]
theorem cov_59 : sl_59.all (fun c => keys_59.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_59 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_59 126 PGT2.P_126 PCT2.P_126 keys_59 = true := by decide +kernel
theorem ok_59 : ∀ c ∈ sl_59, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 126 PGT2.P_126 PCT2.P_126 keys_59 PGT2.ok_126 PCT2.ok_126 sw_59 c hc (List.all_eq_true.mp cov_59 c hc)

def keys_60 : List (Nat × Nat) := [(128, 232)]
theorem cov_60 : sl_60.all (fun c => keys_60.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_60 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_60 128 PGT2.P_128 PCT2.P_128 keys_60 = true := by decide +kernel
theorem ok_60 : ∀ c ∈ sl_60, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 128 PGT2.P_128 PCT2.P_128 keys_60 PGT2.ok_128 PCT2.ok_128 sw_60 c hc (List.all_eq_true.mp cov_60 c hc)

def keys_61 : List (Nat × Nat) := [(130, 233)]
theorem cov_61 : sl_61.all (fun c => keys_61.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_61 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_61 130 PGT2.P_130 PCT2.P_130 keys_61 = true := by decide +kernel
theorem ok_61 : ∀ c ∈ sl_61, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 130 PGT2.P_130 PCT2.P_130 keys_61 PGT2.ok_130 PCT2.ok_130 sw_61 c hc (List.all_eq_true.mp cov_61 c hc)

def keys_62 : List (Nat × Nat) := [(132, 234)]
theorem cov_62 : sl_62.all (fun c => keys_62.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_62 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_62 132 PGT2.P_132 PCT2.P_132 keys_62 = true := by decide +kernel
theorem ok_62 : ∀ c ∈ sl_62, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 132 PGT2.P_132 PCT2.P_132 keys_62 PGT2.ok_132 PCT2.ok_132 sw_62 c hc (List.all_eq_true.mp cov_62 c hc)

def keys_63 : List (Nat × Nat) := [(134, 235)]
theorem cov_63 : sl_63.all (fun c => keys_63.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_63 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_63 134 PGT2.P_134 PCT2.P_134 keys_63 = true := by decide +kernel
theorem ok_63 : ∀ c ∈ sl_63, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 134 PGT2.P_134 PCT2.P_134 keys_63 PGT2.ok_134 PCT2.ok_134 sw_63 c hc (List.all_eq_true.mp cov_63 c hc)

def keys_64 : List (Nat × Nat) := [(136, 236)]
theorem cov_64 : sl_64.all (fun c => keys_64.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_64 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_64 136 PGT2.P_136 PCT2.P_136 keys_64 = true := by decide +kernel
theorem ok_64 : ∀ c ∈ sl_64, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 136 PGT2.P_136 PCT2.P_136 keys_64 PGT2.ok_136 PCT2.ok_136 sw_64 c hc (List.all_eq_true.mp cov_64 c hc)

def keys_65 : List (Nat × Nat) := [(138, 237)]
theorem cov_65 : sl_65.all (fun c => keys_65.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_65 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_65 138 PGT2.P_138 PCT2.P_138 keys_65 = true := by decide +kernel
theorem ok_65 : ∀ c ∈ sl_65, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 138 PGT2.P_138 PCT2.P_138 keys_65 PGT2.ok_138 PCT2.ok_138 sw_65 c hc (List.all_eq_true.mp cov_65 c hc)

def keys_66 : List (Nat × Nat) := [(140, 238)]
theorem cov_66 : sl_66.all (fun c => keys_66.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_66 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_66 140 PGT2.P_140 PCT2.P_140 keys_66 = true := by decide +kernel
theorem ok_66 : ∀ c ∈ sl_66, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 140 PGT2.P_140 PCT2.P_140 keys_66 PGT2.ok_140 PCT2.ok_140 sw_66 c hc (List.all_eq_true.mp cov_66 c hc)

def keys_67 : List (Nat × Nat) := [(142, 239)]
theorem cov_67 : sl_67.all (fun c => keys_67.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_67 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_67 142 PGT2.P_142 PCT2.P_142 keys_67 = true := by decide +kernel
theorem ok_67 : ∀ c ∈ sl_67, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 142 PGT2.P_142 PCT2.P_142 keys_67 PGT2.ok_142 PCT2.ok_142 sw_67 c hc (List.all_eq_true.mp cov_67 c hc)

def keys_68 : List (Nat × Nat) := [(144, 240)]
theorem cov_68 : sl_68.all (fun c => keys_68.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_68 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_68 144 PGT2.P_144 PCT2.P_144 keys_68 = true := by decide +kernel
theorem ok_68 : ∀ c ∈ sl_68, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 144 PGT2.P_144 PCT2.P_144 keys_68 PGT2.ok_144 PCT2.ok_144 sw_68 c hc (List.all_eq_true.mp cov_68 c hc)

def keys_69 : List (Nat × Nat) := [(145, 241)]
theorem cov_69 : sl_69.all (fun c => keys_69.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_69 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_69 145 PGT2.P_145 PCT2.P_145 keys_69 = true := by decide +kernel
theorem ok_69 : ∀ c ∈ sl_69, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 145 PGT2.P_145 PCT2.P_145 keys_69 PGT2.ok_145 PCT2.ok_145 sw_69 c hc (List.all_eq_true.mp cov_69 c hc)

def keys_70 : List (Nat × Nat) := [(147, 242)]
theorem cov_70 : sl_70.all (fun c => keys_70.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_70 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_70 147 PGT2.P_147 PCT2.P_147 keys_70 = true := by decide +kernel
theorem ok_70 : ∀ c ∈ sl_70, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 147 PGT2.P_147 PCT2.P_147 keys_70 PGT2.ok_147 PCT2.ok_147 sw_70 c hc (List.all_eq_true.mp cov_70 c hc)

def keys_71 : List (Nat × Nat) := [(149, 243)]
theorem cov_71 : sl_71.all (fun c => keys_71.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_71 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_71 149 PGT2.P_149 PCT2.P_149 keys_71 = true := by decide +kernel
theorem ok_71 : ∀ c ∈ sl_71, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 149 PGT2.P_149 PCT2.P_149 keys_71 PGT2.ok_149 PCT2.ok_149 sw_71 c hc (List.all_eq_true.mp cov_71 c hc)

def keys_72 : List (Nat × Nat) := [(151, 244)]
theorem cov_72 : sl_72.all (fun c => keys_72.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_72 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_72 151 PGT2.P_151 PCT2.P_151 keys_72 = true := by decide +kernel
theorem ok_72 : ∀ c ∈ sl_72, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 151 PGT2.P_151 PCT2.P_151 keys_72 PGT2.ok_151 PCT2.ok_151 sw_72 c hc (List.all_eq_true.mp cov_72 c hc)

def keys_73 : List (Nat × Nat) := [(153, 245)]
theorem cov_73 : sl_73.all (fun c => keys_73.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_73 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_73 153 PGT2.P_153 PCT2.P_153 keys_73 = true := by decide +kernel
theorem ok_73 : ∀ c ∈ sl_73, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 153 PGT2.P_153 PCT2.P_153 keys_73 PGT2.ok_153 PCT2.ok_153 sw_73 c hc (List.all_eq_true.mp cov_73 c hc)

def keys_74 : List (Nat × Nat) := [(155, 246)]
theorem cov_74 : sl_74.all (fun c => keys_74.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_74 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_74 155 PGT2.P_155 PCT2.P_155 keys_74 = true := by decide +kernel
theorem ok_74 : ∀ c ∈ sl_74, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 155 PGT2.P_155 PCT2.P_155 keys_74 PGT2.ok_155 PCT2.ok_155 sw_74 c hc (List.all_eq_true.mp cov_74 c hc)

def keys_75 : List (Nat × Nat) := [(157, 247)]
theorem cov_75 : sl_75.all (fun c => keys_75.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_75 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_75 157 PGT2.P_157 PCT2.P_157 keys_75 = true := by decide +kernel
theorem ok_75 : ∀ c ∈ sl_75, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 157 PGT2.P_157 PCT2.P_157 keys_75 PGT2.ok_157 PCT2.ok_157 sw_75 c hc (List.all_eq_true.mp cov_75 c hc)

def keys_76 : List (Nat × Nat) := [(159, 248)]
theorem cov_76 : sl_76.all (fun c => keys_76.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_76 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_76 159 PGT2.P_159 PCT2.P_159 keys_76 = true := by decide +kernel
theorem ok_76 : ∀ c ∈ sl_76, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 159 PGT2.P_159 PCT2.P_159 keys_76 PGT2.ok_159 PCT2.ok_159 sw_76 c hc (List.all_eq_true.mp cov_76 c hc)

def keys_77 : List (Nat × Nat) := [(161, 249)]
theorem cov_77 : sl_77.all (fun c => keys_77.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_77 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_77 161 PGT2.P_161 PCT2.P_161 keys_77 = true := by decide +kernel
theorem ok_77 : ∀ c ∈ sl_77, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 161 PGT2.P_161 PCT2.P_161 keys_77 PGT2.ok_161 PCT2.ok_161 sw_77 c hc (List.all_eq_true.mp cov_77 c hc)

def keys_78 : List (Nat × Nat) := [(163, 250)]
theorem cov_78 : sl_78.all (fun c => keys_78.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_78 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_78 163 PGT2.P_163 PCT2.P_163 keys_78 = true := by decide +kernel
theorem ok_78 : ∀ c ∈ sl_78, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 163 PGT2.P_163 PCT2.P_163 keys_78 PGT2.ok_163 PCT2.ok_163 sw_78 c hc (List.all_eq_true.mp cov_78 c hc)

def keys_79 : List (Nat × Nat) := [(165, 251)]
theorem cov_79 : sl_79.all (fun c => keys_79.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_79 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_79 165 PGT2.P_165 PCT2.P_165 keys_79 = true := by decide +kernel
theorem ok_79 : ∀ c ∈ sl_79, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 165 PGT2.P_165 PCT2.P_165 keys_79 PGT2.ok_165 PCT2.ok_165 sw_79 c hc (List.all_eq_true.mp cov_79 c hc)

def keys_80 : List (Nat × Nat) := [(167, 252)]
theorem cov_80 : sl_80.all (fun c => keys_80.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_80 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_80 167 PGT2.P_167 PCT2.P_167 keys_80 = true := by decide +kernel
theorem ok_80 : ∀ c ∈ sl_80, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 167 PGT2.P_167 PCT2.P_167 keys_80 PGT2.ok_167 PCT2.ok_167 sw_80 c hc (List.all_eq_true.mp cov_80 c hc)

def keys_81 : List (Nat × Nat) := [(168, 253)]
theorem cov_81 : sl_81.all (fun c => keys_81.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_81 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_81 168 PGT2.P_168 PCT2.P_168 keys_81 = true := by decide +kernel
theorem ok_81 : ∀ c ∈ sl_81, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 168 PGT2.P_168 PCT2.P_168 keys_81 PGT2.ok_168 PCT2.ok_168 sw_81 c hc (List.all_eq_true.mp cov_81 c hc)

def keys_82 : List (Nat × Nat) := [(170, 254)]
theorem cov_82 : sl_82.all (fun c => keys_82.any (fun k => cellMatchesKey 2 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_82 : checkPlainSweepCerts sharedGridsExt SharedDataInternal.sharedGrid2 chunk16.dpTab 216 962 96 108 PGT2.bins 272 128 136 37 61 PCT2.bins 2 961 WeightMode.linear sl_82 170 PGT2.P_170 PCT2.P_170 keys_82 = true := by decide +kernel
theorem ok_82 : ∀ c ∈ sl_82, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT2.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT2.bins_ok (by decide) noPruned_ch16 170 PGT2.P_170 PCT2.P_170 keys_82 PGT2.ok_170 PCT2.ok_170 sw_82 c hc (List.all_eq_true.mp cov_82 c hc)

def keys_83 : List (Nat × Nat) := [(86, 255)]
theorem cov_83 : sl_83.all (fun c => keys_83.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_83 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk16.dpTab 216 920 96 108 PGT1Lo.bins 272 128 136 32 87 PCT1Lo.bins 1 919 WeightMode.linear sl_83 86 PGT1Lo.P_86 PCT1Lo.P_86 keys_83 = true := by decide +kernel
theorem ok_83 : ∀ c ∈ sl_83, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT1Lo.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT1Lo.bins_ok (by decide) noPruned_ch16 86 PGT1Lo.P_86 PCT1Lo.P_86 keys_83 PGT1Lo.ok_86 PCT1Lo.ok_86 sw_83 c hc (List.all_eq_true.mp cov_83 c hc)

def keys_84 : List (Nat × Nat) := [(87, 256)]
theorem cov_84 : sl_84.all (fun c => keys_84.any (fun k => cellMatchesKey 1 0 WeightMode.linear k.1 k.2 c)) = true := by decide +kernel
theorem sw_84 : checkPlainSweepCerts sharedGridsExt sharedGridExt1 chunk16.dpTab 216 920 96 108 PGT1Lo.bins 272 128 136 32 87 PCT1Lo.bins 1 919 WeightMode.linear sl_84 87 PGT1Lo.P_87 PCT1Lo.P_87 keys_84 = true := by decide +kernel
theorem ok_84 : ∀ c ∈ sl_84, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  checkPlainSweepCerts_sound (by decide) (by decide) (by decide) (by decide) PGT1Lo.bins_ok (by decide) (by decide) (by decide) (by decide) (by decide) PCT1Lo.bins_ok (by decide) noPruned_ch16 87 PGT1Lo.P_87 PCT1Lo.P_87 keys_84 PGT1Lo.ok_87 PCT1Lo.ok_87 sw_84 c hc (List.all_eq_true.mp cov_84 c hc)

theorem rem_85_ok : ∀ c ∈ rem_85, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := by
  rw [rem_85_nil]; intro c hc; nomatch hc
theorem rem_84_ok : ∀ c ∈ rem_84, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_84 hc with
  | Or.inl h => ok_84 c h
  | Or.inr h => rem_85_ok c h
theorem rem_83_ok : ∀ c ∈ rem_83, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_83 hc with
  | Or.inl h => ok_83 c h
  | Or.inr h => rem_84_ok c h
theorem rem_82_ok : ∀ c ∈ rem_82, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_82 hc with
  | Or.inl h => ok_82 c h
  | Or.inr h => rem_83_ok c h
theorem rem_81_ok : ∀ c ∈ rem_81, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_81 hc with
  | Or.inl h => ok_81 c h
  | Or.inr h => rem_82_ok c h
theorem rem_80_ok : ∀ c ∈ rem_80, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_80 hc with
  | Or.inl h => ok_80 c h
  | Or.inr h => rem_81_ok c h
theorem rem_79_ok : ∀ c ∈ rem_79, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_79 hc with
  | Or.inl h => ok_79 c h
  | Or.inr h => rem_80_ok c h
theorem rem_78_ok : ∀ c ∈ rem_78, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_78 hc with
  | Or.inl h => ok_78 c h
  | Or.inr h => rem_79_ok c h
theorem rem_77_ok : ∀ c ∈ rem_77, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_77 hc with
  | Or.inl h => ok_77 c h
  | Or.inr h => rem_78_ok c h
theorem rem_76_ok : ∀ c ∈ rem_76, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_76 hc with
  | Or.inl h => ok_76 c h
  | Or.inr h => rem_77_ok c h
theorem rem_75_ok : ∀ c ∈ rem_75, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_75 hc with
  | Or.inl h => ok_75 c h
  | Or.inr h => rem_76_ok c h
theorem rem_74_ok : ∀ c ∈ rem_74, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_74 hc with
  | Or.inl h => ok_74 c h
  | Or.inr h => rem_75_ok c h
theorem rem_73_ok : ∀ c ∈ rem_73, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_73 hc with
  | Or.inl h => ok_73 c h
  | Or.inr h => rem_74_ok c h
theorem rem_72_ok : ∀ c ∈ rem_72, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_72 hc with
  | Or.inl h => ok_72 c h
  | Or.inr h => rem_73_ok c h
theorem rem_71_ok : ∀ c ∈ rem_71, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_71 hc with
  | Or.inl h => ok_71 c h
  | Or.inr h => rem_72_ok c h
theorem rem_70_ok : ∀ c ∈ rem_70, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_70 hc with
  | Or.inl h => ok_70 c h
  | Or.inr h => rem_71_ok c h
theorem rem_69_ok : ∀ c ∈ rem_69, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_69 hc with
  | Or.inl h => ok_69 c h
  | Or.inr h => rem_70_ok c h
theorem rem_68_ok : ∀ c ∈ rem_68, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_68 hc with
  | Or.inl h => ok_68 c h
  | Or.inr h => rem_69_ok c h
theorem rem_67_ok : ∀ c ∈ rem_67, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_67 hc with
  | Or.inl h => ok_67 c h
  | Or.inr h => rem_68_ok c h
theorem rem_66_ok : ∀ c ∈ rem_66, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_66 hc with
  | Or.inl h => ok_66 c h
  | Or.inr h => rem_67_ok c h
theorem rem_65_ok : ∀ c ∈ rem_65, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_65 hc with
  | Or.inl h => ok_65 c h
  | Or.inr h => rem_66_ok c h
theorem rem_64_ok : ∀ c ∈ rem_64, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_64 hc with
  | Or.inl h => ok_64 c h
  | Or.inr h => rem_65_ok c h
theorem rem_63_ok : ∀ c ∈ rem_63, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_63 hc with
  | Or.inl h => ok_63 c h
  | Or.inr h => rem_64_ok c h
theorem rem_62_ok : ∀ c ∈ rem_62, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_62 hc with
  | Or.inl h => ok_62 c h
  | Or.inr h => rem_63_ok c h
theorem rem_61_ok : ∀ c ∈ rem_61, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_61 hc with
  | Or.inl h => ok_61 c h
  | Or.inr h => rem_62_ok c h
theorem rem_60_ok : ∀ c ∈ rem_60, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_60 hc with
  | Or.inl h => ok_60 c h
  | Or.inr h => rem_61_ok c h
theorem rem_59_ok : ∀ c ∈ rem_59, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_59 hc with
  | Or.inl h => ok_59 c h
  | Or.inr h => rem_60_ok c h
theorem rem_58_ok : ∀ c ∈ rem_58, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_58 hc with
  | Or.inl h => ok_58 c h
  | Or.inr h => rem_59_ok c h
theorem rem_57_ok : ∀ c ∈ rem_57, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_57 hc with
  | Or.inl h => ok_57 c h
  | Or.inr h => rem_58_ok c h
theorem rem_56_ok : ∀ c ∈ rem_56, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_56 hc with
  | Or.inl h => ok_56 c h
  | Or.inr h => rem_57_ok c h
theorem rem_55_ok : ∀ c ∈ rem_55, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_55 hc with
  | Or.inl h => ok_55 c h
  | Or.inr h => rem_56_ok c h
theorem rem_54_ok : ∀ c ∈ rem_54, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_54 hc with
  | Or.inl h => ok_54 c h
  | Or.inr h => rem_55_ok c h
theorem rem_53_ok : ∀ c ∈ rem_53, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_53 hc with
  | Or.inl h => ok_53 c h
  | Or.inr h => rem_54_ok c h
theorem rem_52_ok : ∀ c ∈ rem_52, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_52 hc with
  | Or.inl h => ok_52 c h
  | Or.inr h => rem_53_ok c h
theorem rem_51_ok : ∀ c ∈ rem_51, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_51 hc with
  | Or.inl h => ok_51 c h
  | Or.inr h => rem_52_ok c h
theorem rem_50_ok : ∀ c ∈ rem_50, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_50 hc with
  | Or.inl h => ok_50 c h
  | Or.inr h => rem_51_ok c h
theorem rem_49_ok : ∀ c ∈ rem_49, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_49 hc with
  | Or.inl h => ok_49 c h
  | Or.inr h => rem_50_ok c h
theorem rem_48_ok : ∀ c ∈ rem_48, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_48 hc with
  | Or.inl h => ok_48 c h
  | Or.inr h => rem_49_ok c h
theorem rem_47_ok : ∀ c ∈ rem_47, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_47 hc with
  | Or.inl h => ok_47 c h
  | Or.inr h => rem_48_ok c h
theorem rem_46_ok : ∀ c ∈ rem_46, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_46 hc with
  | Or.inl h => ok_46 c h
  | Or.inr h => rem_47_ok c h
theorem rem_45_ok : ∀ c ∈ rem_45, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_45 hc with
  | Or.inl h => ok_45 c h
  | Or.inr h => rem_46_ok c h
theorem rem_44_ok : ∀ c ∈ rem_44, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_44 hc with
  | Or.inl h => ok_44 c h
  | Or.inr h => rem_45_ok c h
theorem rem_43_ok : ∀ c ∈ rem_43, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_43 hc with
  | Or.inl h => ok_43 c h
  | Or.inr h => rem_44_ok c h
theorem rem_42_ok : ∀ c ∈ rem_42, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_42 hc with
  | Or.inl h => ok_42 c h
  | Or.inr h => rem_43_ok c h
theorem rem_41_ok : ∀ c ∈ rem_41, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_41 hc with
  | Or.inl h => ok_41 c h
  | Or.inr h => rem_42_ok c h
theorem rem_40_ok : ∀ c ∈ rem_40, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_40 hc with
  | Or.inl h => ok_40 c h
  | Or.inr h => rem_41_ok c h
theorem rem_39_ok : ∀ c ∈ rem_39, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_39 hc with
  | Or.inl h => ok_39 c h
  | Or.inr h => rem_40_ok c h
theorem rem_38_ok : ∀ c ∈ rem_38, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_38 hc with
  | Or.inl h => ok_38 c h
  | Or.inr h => rem_39_ok c h
theorem rem_37_ok : ∀ c ∈ rem_37, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_37 hc with
  | Or.inl h => ok_37 c h
  | Or.inr h => rem_38_ok c h
theorem rem_36_ok : ∀ c ∈ rem_36, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_36 hc with
  | Or.inl h => ok_36 c h
  | Or.inr h => rem_37_ok c h
theorem rem_35_ok : ∀ c ∈ rem_35, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_35 hc with
  | Or.inl h => ok_35 c h
  | Or.inr h => rem_36_ok c h
theorem rem_34_ok : ∀ c ∈ rem_34, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_34 hc with
  | Or.inl h => ok_34 c h
  | Or.inr h => rem_35_ok c h
theorem rem_33_ok : ∀ c ∈ rem_33, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_33 hc with
  | Or.inl h => ok_33 c h
  | Or.inr h => rem_34_ok c h
theorem rem_32_ok : ∀ c ∈ rem_32, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_32 hc with
  | Or.inl h => ok_32 c h
  | Or.inr h => rem_33_ok c h
theorem rem_31_ok : ∀ c ∈ rem_31, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_31 hc with
  | Or.inl h => ok_31 c h
  | Or.inr h => rem_32_ok c h
theorem rem_30_ok : ∀ c ∈ rem_30, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_30 hc with
  | Or.inl h => ok_30 c h
  | Or.inr h => rem_31_ok c h
theorem rem_29_ok : ∀ c ∈ rem_29, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_29 hc with
  | Or.inl h => ok_29 c h
  | Or.inr h => rem_30_ok c h
theorem rem_28_ok : ∀ c ∈ rem_28, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_28 hc with
  | Or.inl h => ok_28 c h
  | Or.inr h => rem_29_ok c h
theorem rem_27_ok : ∀ c ∈ rem_27, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_27 hc with
  | Or.inl h => ok_27 c h
  | Or.inr h => rem_28_ok c h
theorem rem_26_ok : ∀ c ∈ rem_26, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_26 hc with
  | Or.inl h => ok_26 c h
  | Or.inr h => rem_27_ok c h
theorem rem_25_ok : ∀ c ∈ rem_25, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_25 hc with
  | Or.inl h => ok_25 c h
  | Or.inr h => rem_26_ok c h
theorem rem_24_ok : ∀ c ∈ rem_24, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_24 hc with
  | Or.inl h => ok_24 c h
  | Or.inr h => rem_25_ok c h
theorem rem_23_ok : ∀ c ∈ rem_23, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_23 hc with
  | Or.inl h => ok_23 c h
  | Or.inr h => rem_24_ok c h
theorem rem_22_ok : ∀ c ∈ rem_22, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_22 hc with
  | Or.inl h => ok_22 c h
  | Or.inr h => rem_23_ok c h
theorem rem_21_ok : ∀ c ∈ rem_21, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_21 hc with
  | Or.inl h => ok_21 c h
  | Or.inr h => rem_22_ok c h
theorem rem_20_ok : ∀ c ∈ rem_20, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_20 hc with
  | Or.inl h => ok_20 c h
  | Or.inr h => rem_21_ok c h
theorem rem_19_ok : ∀ c ∈ rem_19, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_19 hc with
  | Or.inl h => ok_19 c h
  | Or.inr h => rem_20_ok c h
theorem rem_18_ok : ∀ c ∈ rem_18, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 2 rem_18 hc with
  | Or.inl h => ok_18 c h
  | Or.inr h => rem_19_ok c h
theorem rem_17_ok : ∀ c ∈ rem_17, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_17 hc with
  | Or.inl h => ok_17 c h
  | Or.inr h => rem_18_ok c h
theorem rem_16_ok : ∀ c ∈ rem_16, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_16 hc with
  | Or.inl h => ok_16 c h
  | Or.inr h => rem_17_ok c h
theorem rem_15_ok : ∀ c ∈ rem_15, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_15 hc with
  | Or.inl h => ok_15 c h
  | Or.inr h => rem_16_ok c h
theorem rem_14_ok : ∀ c ∈ rem_14, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_14 hc with
  | Or.inl h => ok_14 c h
  | Or.inr h => rem_15_ok c h
theorem rem_13_ok : ∀ c ∈ rem_13, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_13 hc with
  | Or.inl h => ok_13 c h
  | Or.inr h => rem_14_ok c h
theorem rem_12_ok : ∀ c ∈ rem_12, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_12 hc with
  | Or.inl h => ok_12 c h
  | Or.inr h => rem_13_ok c h
theorem rem_11_ok : ∀ c ∈ rem_11, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_11 hc with
  | Or.inl h => ok_11 c h
  | Or.inr h => rem_12_ok c h
theorem rem_10_ok : ∀ c ∈ rem_10, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_10 hc with
  | Or.inl h => ok_10 c h
  | Or.inr h => rem_11_ok c h
theorem rem_9_ok : ∀ c ∈ rem_9, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_9 hc with
  | Or.inl h => ok_9 c h
  | Or.inr h => rem_10_ok c h
theorem rem_8_ok : ∀ c ∈ rem_8, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_8 hc with
  | Or.inl h => ok_8 c h
  | Or.inr h => rem_9_ok c h
theorem rem_7_ok : ∀ c ∈ rem_7, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_7 hc with
  | Or.inl h => ok_7 c h
  | Or.inr h => rem_8_ok c h
theorem rem_6_ok : ∀ c ∈ rem_6, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_6 hc with
  | Or.inl h => ok_6 c h
  | Or.inr h => rem_7_ok c h
theorem rem_5_ok : ∀ c ∈ rem_5, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_5 hc with
  | Or.inl h => ok_5 c h
  | Or.inr h => rem_6_ok c h
theorem rem_4_ok : ∀ c ∈ rem_4, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_4 hc with
  | Or.inl h => ok_4 c h
  | Or.inr h => rem_5_ok c h
theorem rem_3_ok : ∀ c ∈ rem_3, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_3 hc with
  | Or.inl h => ok_3 c h
  | Or.inr h => rem_4_ok c h
theorem rem_2_ok : ∀ c ∈ rem_2, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_2 hc with
  | Or.inl h => ok_2 c h
  | Or.inr h => rem_3_ok c h
theorem rem_1_ok : ∀ c ∈ rem_1, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_1 hc with
  | Or.inl h => ok_1 c h
  | Or.inr h => rem_2_ok c h
theorem rem_0_ok : ∀ c ∈ rem_0, OrdCellCertOK sharedGridsExt chunk16.dpTab (fun _ => 0) c := fun c hc =>
  match mem_take_or_drop 1 rem_0 hc with
  | Or.inl h => ok_0 c h
  | Or.inr h => rem_1_ok c h
end OrdCh16Internal

theorem ordCh16_valid : ∀ (tml : Nat → Int), ∀ c ∈ chunk16.certs, OrdCellCertOK sharedGridsExt chunk16.dpTab tml c :=
  fun tml c hc => ordCellCertOK_congr_noPruned noPruned_ch16 (OrdCh16Internal.rem_0_ok c hc)

end BuchstabSwitchingK2.FiniteSlabs
