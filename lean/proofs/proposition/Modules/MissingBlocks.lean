/-
Original finite Shallit draft by wanghuan-520, topic issue 2, CC BY 4.0.
Original source: Jeffrey Shallit, Robert Israel and Chai Wah Wu,
OEIS A337252 revision 49. Adaptation of the eight negative cases into
100-root checks and real local verification: Codex gpt-6.1-sol,
codex/root/balanced_prefreeze, 2026-12-31. Compiler budgets are defaults.
-/
import DigitBags

namespace ShallitMissingEven

theorem block0_00 : checkedBlock 0 0 = true := by decide

theorem block2_00 : checkedBlock 2 0 = true := by decide

theorem block4_00 : checkedBlock 4 0 = true := by decide

theorem block6_00 : checkedBlock 6 0 = true := by decide

theorem block16_00 : checkedBlock 16 0 = true := by decide

theorem block16_01 : checkedBlock 16 100 = true := by decide

theorem block16_02 : checkedBlock 16 200 = true := by decide

theorem block16_03 : checkedBlock 16 300 = true := by decide

theorem block18_00 : checkedBlock 18 0 = true := by decide

theorem block18_01 : checkedBlock 18 100 = true := by decide

theorem block18_02 : checkedBlock 18 200 = true := by decide

theorem block18_03 : checkedBlock 18 300 = true := by decide

theorem block18_04 : checkedBlock 18 400 = true := by decide

theorem block18_05 : checkedBlock 18 500 = true := by decide

theorem block18_06 : checkedBlock 18 600 = true := by decide

theorem block18_07 : checkedBlock 18 700 = true := by decide

theorem block18_08 : checkedBlock 18 800 = true := by decide

theorem block18_09 : checkedBlock 18 900 = true := by decide

theorem block22_00 : checkedBlock 22 0 = true := by decide

theorem block22_01 : checkedBlock 22 100 = true := by decide

theorem block22_02 : checkedBlock 22 200 = true := by decide

theorem block22_03 : checkedBlock 22 300 = true := by decide

theorem block22_04 : checkedBlock 22 400 = true := by decide

theorem block22_05 : checkedBlock 22 500 = true := by decide

theorem block22_06 : checkedBlock 22 600 = true := by decide

theorem block22_07 : checkedBlock 22 700 = true := by decide

theorem block22_08 : checkedBlock 22 800 = true := by decide

theorem block22_09 : checkedBlock 22 900 = true := by decide

theorem block22_10 : checkedBlock 22 1000 = true := by decide

theorem block22_11 : checkedBlock 22 1100 = true := by decide

theorem block22_12 : checkedBlock 22 1200 = true := by decide

theorem block22_13 : checkedBlock 22 1300 = true := by decide

theorem block22_14 : checkedBlock 22 1400 = true := by decide

theorem block22_15 : checkedBlock 22 1500 = true := by decide

theorem block22_16 : checkedBlock 22 1600 = true := by decide

theorem block22_17 : checkedBlock 22 1700 = true := by decide

theorem block22_18 : checkedBlock 22 1800 = true := by decide

theorem block22_19 : checkedBlock 22 1900 = true := by decide

theorem block22_20 : checkedBlock 22 2000 = true := by decide

theorem block22_21 : checkedBlock 22 2100 = true := by decide

theorem block22_22 : checkedBlock 22 2200 = true := by decide

theorem block22_23 : checkedBlock 22 2300 = true := by decide

theorem block22_24 : checkedBlock 22 2400 = true := by decide

theorem block22_25 : checkedBlock 22 2500 = true := by decide

theorem block22_26 : checkedBlock 22 2600 = true := by decide

theorem block22_27 : checkedBlock 22 2700 = true := by decide

theorem block22_28 : checkedBlock 22 2800 = true := by decide

theorem block22_29 : checkedBlock 22 2900 = true := by decide

theorem block22_30 : checkedBlock 22 3000 = true := by decide

theorem block22_31 : checkedBlock 22 3100 = true := by decide

theorem block24_00 : checkedBlock 24 0 = true := by decide

theorem block24_01 : checkedBlock 24 100 = true := by decide

theorem block24_02 : checkedBlock 24 200 = true := by decide

theorem block24_03 : checkedBlock 24 300 = true := by decide

theorem block24_04 : checkedBlock 24 400 = true := by decide

theorem block24_05 : checkedBlock 24 500 = true := by decide

theorem block24_06 : checkedBlock 24 600 = true := by decide

theorem block24_07 : checkedBlock 24 700 = true := by decide

theorem block24_08 : checkedBlock 24 800 = true := by decide

theorem block24_09 : checkedBlock 24 900 = true := by decide

theorem block24_10 : checkedBlock 24 1000 = true := by decide

theorem block24_11 : checkedBlock 24 1100 = true := by decide

theorem block24_12 : checkedBlock 24 1200 = true := by decide

theorem block24_13 : checkedBlock 24 1300 = true := by decide

theorem block24_14 : checkedBlock 24 1400 = true := by decide

theorem block24_15 : checkedBlock 24 1500 = true := by decide

theorem block24_16 : checkedBlock 24 1600 = true := by decide

theorem block24_17 : checkedBlock 24 1700 = true := by decide

theorem block24_18 : checkedBlock 24 1800 = true := by decide

theorem block24_19 : checkedBlock 24 1900 = true := by decide

theorem block24_20 : checkedBlock 24 2000 = true := by decide

theorem block24_21 : checkedBlock 24 2100 = true := by decide

theorem block24_22 : checkedBlock 24 2200 = true := by decide

theorem block24_23 : checkedBlock 24 2300 = true := by decide

theorem block24_24 : checkedBlock 24 2400 = true := by decide

theorem block24_25 : checkedBlock 24 2500 = true := by decide

theorem block24_26 : checkedBlock 24 2600 = true := by decide

theorem block24_27 : checkedBlock 24 2700 = true := by decide

theorem block24_28 : checkedBlock 24 2800 = true := by decide

theorem block24_29 : checkedBlock 24 2900 = true := by decide

theorem block24_30 : checkedBlock 24 3000 = true := by decide

theorem block24_31 : checkedBlock 24 3100 = true := by decide

theorem block24_32 : checkedBlock 24 3200 = true := by decide

theorem block24_33 : checkedBlock 24 3300 = true := by decide

theorem block24_34 : checkedBlock 24 3400 = true := by decide

theorem block24_35 : checkedBlock 24 3500 = true := by decide

theorem block24_36 : checkedBlock 24 3600 = true := by decide

theorem block24_37 : checkedBlock 24 3700 = true := by decide

theorem block24_38 : checkedBlock 24 3800 = true := by decide

theorem block24_39 : checkedBlock 24 3900 = true := by decide

theorem block24_40 : checkedBlock 24 4000 = true := by decide

theorem block24_41 : checkedBlock 24 4100 = true := by decide

theorem block24_42 : checkedBlock 24 4200 = true := by decide

theorem block24_43 : checkedBlock 24 4300 = true := by decide

theorem block24_44 : checkedBlock 24 4400 = true := by decide

theorem block24_45 : checkedBlock 24 4500 = true := by decide

theorem block24_46 : checkedBlock 24 4600 = true := by decide

theorem block24_47 : checkedBlock 24 4700 = true := by decide

theorem block24_48 : checkedBlock 24 4800 = true := by decide

theorem block24_49 : checkedBlock 24 4900 = true := by decide

theorem block24_50 : checkedBlock 24 5000 = true := by decide

theorem block24_51 : checkedBlock 24 5100 = true := by decide

theorem block24_52 : checkedBlock 24 5200 = true := by decide

theorem block24_53 : checkedBlock 24 5300 = true := by decide

theorem block24_54 : checkedBlock 24 5400 = true := by decide

theorem block24_55 : checkedBlock 24 5500 = true := by decide

theorem block24_56 : checkedBlock 24 5600 = true := by decide

theorem block24_57 : checkedBlock 24 5700 = true := by decide

theorem block24_58 : checkedBlock 24 5800 = true := by decide

theorem block24_59 : checkedBlock 24 5900 = true := by decide

theorem block24_60 : checkedBlock 24 6000 = true := by decide

theorem block24_61 : checkedBlock 24 6100 = true := by decide

theorem block24_62 : checkedBlock 24 6200 = true := by decide

theorem block24_63 : checkedBlock 24 6300 = true := by decide

theorem block24_64 : checkedBlock 24 6400 = true := by decide

theorem block24_65 : checkedBlock 24 6500 = true := by decide

theorem block24_66 : checkedBlock 24 6600 = true := by decide

theorem block24_67 : checkedBlock 24 6700 = true := by decide

theorem block24_68 : checkedBlock 24 6800 = true := by decide

theorem block24_69 : checkedBlock 24 6900 = true := by decide

theorem block24_70 : checkedBlock 24 7000 = true := by decide

theorem block24_71 : checkedBlock 24 7100 = true := by decide

theorem block24_72 : checkedBlock 24 7200 = true := by decide

theorem block24_73 : checkedBlock 24 7300 = true := by decide

theorem block24_74 : checkedBlock 24 7400 = true := by decide

theorem block24_75 : checkedBlock 24 7500 = true := by decide

theorem block24_76 : checkedBlock 24 7600 = true := by decide

theorem block24_77 : checkedBlock 24 7700 = true := by decide

theorem block24_78 : checkedBlock 24 7800 = true := by decide

theorem block24_79 : checkedBlock 24 7900 = true := by decide

theorem block24_80 : checkedBlock 24 8000 = true := by decide

theorem block24_81 : checkedBlock 24 8100 = true := by decide

theorem block24_82 : checkedBlock 24 8200 = true := by decide

theorem block24_83 : checkedBlock 24 8300 = true := by decide

theorem block24_84 : checkedBlock 24 8400 = true := by decide

theorem block24_85 : checkedBlock 24 8500 = true := by decide

theorem block24_86 : checkedBlock 24 8600 = true := by decide

theorem block24_87 : checkedBlock 24 8700 = true := by decide

theorem block24_88 : checkedBlock 24 8800 = true := by decide

theorem block24_89 : checkedBlock 24 8900 = true := by decide

theorem block24_90 : checkedBlock 24 9000 = true := by decide

theorem block24_91 : checkedBlock 24 9100 = true := by decide

theorem block24_92 : checkedBlock 24 9200 = true := by decide

theorem block24_93 : checkedBlock 24 9300 = true := by decide

theorem block24_94 : checkedBlock 24 9400 = true := by decide

theorem block24_95 : checkedBlock 24 9500 = true := by decide

theorem block24_96 : checkedBlock 24 9600 = true := by decide

theorem block24_97 : checkedBlock 24 9700 = true := by decide

theorem block24_98 : checkedBlock 24 9800 = true := by decide

theorem block24_99 : checkedBlock 24 9900 = true := by decide

end ShallitMissingEven

