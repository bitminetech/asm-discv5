import Models.Discv5StepImage
import Models.Discv5EntrySetRISCV64
import Proofs.RISCV64LinuxRAM

namespace Discv5.Step.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding encodingAt)
open Discv5.Bucket.RISCV64 (storeSite loadSite)
open Discv5.Action.RISCV64 (move cadd scalar)
open Discv5.EntrySet.RISCV64 (li)
private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def sites (_layout : LinkLayout) : List Site :=
  [⟨0,.compressed 0x7159,.C_ADDI16SP (-7),.ITYPE (-112,r 2,r 2,.ADDI)⟩,
   storeSite 2 0xe006 0 (r 1),
   storeSite 4 0xe422 1 (r 8),
   storeSite 6 0xe826 2 (r 9),
   storeSite 8 0xec4a 3 (r 18),
   storeSite 10 0xf04e 4 (r 19),
   storeSite 12 0xf452 5 (r 20),
   storeSite 14 0xf856 6 (r 21),
   storeSite 16 0xfc5a 7 (r 22),
   storeSite 18 0xe0de 8 (r 23),
   storeSite 20 0xe4e2 9 (r 24),
   storeSite 22 0xe8e6 10 (r 25),
   storeSite 24 0xecea 11 (r 26),
   storeSite 26 0xf0ee 12 (r 27),
   move 28 0x84aa (r 9) (r 10),
   move 30 0x892e (r 18) (r 11),
   move 32 0x89b2 (r 19) (r 12),
   move 34 0x8a36 (r 20) (r 13),
   move 36 0x8aba (r 21) (r 14),
   li 38 0x4505 1 (r 10),
   scalar 40 0x000a3283 (.LOAD (0,r 20,r 5,false,8)),
   ⟨44,.compressed 0x68c1,.C_LUI (16,r 17),.UTYPE (16,r 17,.LUI)⟩,
   scalar 46 0x1f12e263 (.BTYPE (484,r 17,r 5,.BLTU)),
   scalar 50 0x0089b283 (.LOAD (8,r 19,r 5,false,8)),
   scalar 54 0x00598b33 (.RTYPE (r 5,r 19,r 22,.ADD)),
   scalar 58 0x0109b283 (.LOAD (16,r 19,r 5,false,8)),
   scalar 62 0x005b0bb3 (.RTYPE (r 5,r 22,r 23,.ADD)),
   li 66 0x4c01 0 (r 24),
   li 68 0x450d 3 (r 10),
   scalar 70 0x137b7063 (.BTYPE (288,r 23,r 22,.BGEU)),
   scalar 74 0x416b82b3 (.RTYPE (r 22,r 23,r 5,.SUB)),
   li 78 0x48c1 16 (r 17),
   scalar 80 0x1d12e163 (.BTYPE (450,r 17,r 5,.BLTU)),
   scalar 84 0x000b3303 (.LOAD (0,r 22,r 6,false,8)),
   li 88 0x48c1 16 (r 17),
   scalar 90 0x1b136c63 (.BTYPE (440,r 17,r 6,.BLTU)),
   scalar 94 0x00737393 (.ITYPE (7,r 6,r 7,.ANDI)),
   scalar 98 0x1a039863 (.BTYPE (432,r 0,r 7,.BNE)),
   scalar 102 0x1a62e663 (.BTYPE (428,r 6,r 5,.BLTU)),
   scalar 106 0x008b3383 (.LOAD (8,r 22,r 7,false,8)),
   li 110 0x4885 1 (r 17),
   scalar 112 0x03139963 (.BTYPE (50,r 17,r 7,.BNE)),
   scalar 116 0x03800893 (.ITYPE (56,r 0,r 17,.ADDI)),
   scalar 120 0x19136d63 (.BTYPE (410,r 17,r 6,.BLTU)),
   scalar 124 0x030b3e03 (.LOAD (48,r 22,r 28,false,8)),
   scalar 128 0x50000893 (.ITYPE (1280,r 0,r 17,.ADDI)),
   scalar 132 0x19c8e763 (.BTYPE (398,r 28,r 17,.BLTU)),
   scalar 136 0xfc830e93 (.ITYPE (-56,r 6,r 29,.ADDI)),
   scalar 140 0x19cee363 (.BTYPE (390,r 28,r 29,.BLTU)),
   scalar 144 0x018b3e03 (.LOAD (24,r 22,r 28,false,8)),
   li 148 0x4891 4 (r 17),
   scalar 150 0x0d1e0363 (.BTYPE (198,r 17,r 28,.BEQ)),
   li 154 0x4899 6 (r 17),
   scalar 156 0x0d1e0063 (.BTYPE (192,r 17,r 28,.BEQ)),
   ⟨160,.compressed 0xaa8d,.C_J (185),.JAL (370,r 0)⟩,
   li 162 0x4889 2 (r 17),
   scalar 164 0x01139c63 (.BTYPE (24,r 17,r 7,.BNE)),
   li 168 0x48e1 24 (r 17),
   scalar 170 0x17136463 (.BTYPE (360,r 17,r 6,.BLTU)),
   scalar 174 0x010b3e03 (.LOAD (16,r 22,r 28,false,8)),
   scalar 178 0xfe830e93 (.ITYPE (-24,r 6,r 29,.ADDI)),
   scalar 182 0x15ceee63 (.BTYPE (348,r 28,r 29,.BLTU)),
   ⟨186,.compressed 0xa04d,.C_J (81),.JAL (162,r 0)⟩,
   li 188 0x488d 3 (r 17),
   scalar 190 0x01139763 (.BTYPE (14,r 17,r 7,.BNE)),
   scalar 194 0x03000893 (.ITYPE (48,r 0,r 17,.ADDI)),
   scalar 198 0x15136663 (.BTYPE (332,r 17,r 6,.BLTU)),
   ⟨202,.compressed 0xa849,.C_J (73),.JAL (146,r 0)⟩,
   li 204 0x4891 4 (r 17),
   scalar 206 0x03139463 (.BTYPE (40,r 17,r 7,.BNE)),
   scalar 210 0x03000893 (.ITYPE (48,r 0,r 17,.ADDI)),
   scalar 214 0x13136e63 (.BTYPE (316,r 17,r 6,.BLTU)),
   scalar 218 0x018b3e03 (.LOAD (24,r 22,r 28,false,8)),
   li 222 0x4891 4 (r 17),
   scalar 224 0x011e0563 (.BTYPE (10,r 17,r 28,.BEQ)),
   li 228 0x4899 6 (r 17),
   scalar 230 0x131e1663 (.BTYPE (300,r 17,r 28,.BNE)),
   scalar 234 0x010b3e03 (.LOAD (16,r 22,r 28,false,8)),
   ⟨238,.compressed 0x68c1,.C_LUI (16,r 17),.UTYPE (16,r 17,.LUI)⟩,
   scalar 240 0x131e7163 (.BTYPE (290,r 17,r 28,.BGEU)),
   ⟨244,.compressed 0xa0a5,.C_J (52),.JAL (104,r 0)⟩,
   li 246 0x4895 5 (r 17),
   scalar 248 0x05139163 (.BTYPE (66,r 17,r 7,.BNE)),
   scalar 252 0x03000893 (.ITYPE (48,r 0,r 17,.ADDI)),
   scalar 256 0x11136963 (.BTYPE (274,r 17,r 6,.BLTU)),
   scalar 260 0x010b3e03 (.LOAD (16,r 22,r 28,false,8)),
   scalar 264 0x100e0563 (.BTYPE (266,r 0,r 28,.BEQ)),
   li 268 0x48c1 16 (r 17),
   scalar 270 0x11c8e263 (.BTYPE (260,r 28,r 17,.BLTU)),
   scalar 274 0x028b3e83 (.LOAD (40,r 22,r 29,false,8)),
   scalar 278 0x04000893 (.ITYPE (64,r 0,r 17,.ADDI)),
   scalar 282 0x0fd8ec63 (.BTYPE (248,r 29,r 17,.BLTU)),
   scalar 286 0xfd030f13 (.ITYPE (-48,r 6,r 30,.ADDI)),
   scalar 290 0x0fdf6863 (.BTYPE (240,r 29,r 30,.BLTU)),
   scalar 294 0x018b0513 (.ITYPE (24,r 22,r 10,.ADDI)),
   move 298 0x85f2 (r 11) (r 28),
   scalar 300 0xc75ff0ef (.JAL (-908,r 1)),
   move 304 0x82aa (r 5) (r 10),
   li 306 0x450d 3 (r 10),
   scalar 308 0x0c029f63 (.BTYPE (222,r 0,r 5,.BNE)),
   ⟨312,.compressed 0xa015,.C_J (18),.JAL (36,r 0)⟩,
   li 314 0x4899 6 (r 17),
   scalar 316 0x01139763 (.BTYPE (14,r 17,r 7,.BNE)),
   scalar 320 0x03800893 (.ITYPE (56,r 0,r 17,.ADDI)),
   scalar 324 0x0d136763 (.BTYPE (206,r 17,r 6,.BLTU)),
   ⟨328,.compressed 0xa811,.C_J (10),.JAL (20,r 0)⟩,
   li 330 0x489d 7 (r 17),
   scalar 332 0x0d13e363 (.BTYPE (198,r 17,r 7,.BLTU)),
   li 336 0x48a1 8 (r 17),
   scalar 338 0x0c78e063 (.BTYPE (192,r 7,r 17,.BLTU)),
   li 342 0x48e1 24 (r 17),
   scalar 344 0x0b136d63 (.BTYPE (186,r 17,r 6,.BLTU)),
   scalar 348 0x000b3303 (.LOAD (0,r 22,r 6,false,8)),
   cadd 352 0x9b1a (r 22) (r 6),
   ⟨354,.compressed 0x0c05,.C_ADDI (1,r 24),.ITYPE (1,r 24,r 24,.ADDI)⟩,
   ⟨356,.compressed 0xb5c5,.C_J (-144),.JAL (-288,r 0)⟩,
   li 358 0x4505 1 (r 10),
   scalar 360 0x000ab283 (.LOAD (0,r 21,r 5,false,8)),
   li 364 0x48e1 24 (r 17),
   scalar 366 0x0b12e263 (.BTYPE (164,r 17,r 5,.BLTU)),
   ⟨370,.compressed 0x12a1,.C_ADDI (-24,r 5),.ITYPE (-24,r 5,r 5,.ADDI)⟩,
   ⟨372,.compressed 0x6311,.C_LUI (4,r 6),.UTYPE (4,r 6,.LUI)⟩,
   scalar 374 0x026c0333 (.MUL (r 6,r 24,r 6,⟨.Low,.Signed,.Signed⟩)),
   ⟨378,.compressed 0x63a1,.C_LUI (8,r 7),.UTYPE (8,r 7,.LUI)⟩,
   cadd 380 0x931e (r 6) (r 7),
   scalar 382 0x0862ea63 (.BTYPE (148,r 6,r 5,.BLTU)),
   scalar 386 0x00093283 (.LOAD (0,r 18,r 5,false,8)),
   scalar 390 0x0984b303 (.LOAD (152,r 9,r 6,false,8)),
   scalar 394 0x0062f363 (.BTYPE (6,r 6,r 5,.BGEU)),
   move 398 0x829a (r 5) (r 6),
   scalar 400 0x0854bc23 (.STORE (152,r 5,r 9,8)),
   scalar 404 0x005a3c23 (.STORE (24,r 5,r 20,8)),
   scalar 408 0x009a3423 (.STORE (8,r 9,r 20,8)),
   scalar 412 0x015a3823 (.STORE (16,r 21,r 20,8)),
   move 416 0x8526 (r 10) (r 9),
   scalar 418 0x00890593 (.ITYPE (8,r 18,r 11,.ADDI)),
   scalar 422 0x95afc0ef (.JAL (-16038,r 1)),
   li 426 0x42e1 24 (r 5),
   scalar 428 0x005ab423 (.STORE (8,r 5,r 21,8)),
   scalar 432 0x000ab823 (.STORE (16,r 0,r 21,8)),
   scalar 436 0x0089b283 (.LOAD (8,r 19,r 5,false,8)),
   scalar 440 0x00598b33 (.RTYPE (r 5,r 19,r 22,.ADD)),
   scalar 444 0x057b7463 (.BTYPE (72,r 23,r 22,.BGEU)),
   move 448 0x8cda (r 25) (r 22),
   scalar 450 0x000cb283 (.LOAD (0,r 25,r 5,false,8)),
   cadd 454 0x9b16 (r 22) (r 5),
   scalar 456 0x008cb283 (.LOAD (8,r 25,r 5,false,8)),
   move 460 0x8552 (r 10) (r 20),
   move 462 0x85e6 (r 11) (r 25),
   li 464 0x4885 1 (r 17),
   scalar 466 0x01129563 (.BTYPE (10,r 17,r 5,.BNE)),
   scalar 470 0x97bff0ef (.JAL (-1670,r 1)),
   ⟨474,.compressed 0xb7cd,.C_J (-15),.JAL (-30,r 0)⟩,
   li 476 0x4889 2 (r 17),
   scalar 478 0x01129563 (.BTYPE (10,r 17,r 5,.BNE)),
   scalar 482 0xa4fff0ef (.JAL (-1458,r 1)),
   ⟨486,.compressed 0xbfd9,.C_J (-21),.JAL (-42,r 0)⟩,
   li 488 0x488d 3 (r 17),
   scalar 490 0x01129763 (.BTYPE (14,r 17,r 5,.BNE)),
   scalar 494 0x010c8593 (.ITYPE (16,r 25,r 11,.ADDI)),
   scalar 498 0x8affe0ef (.JAL (-5970,r 1)),
   ⟨502,.compressed 0xb7d9,.C_J (-29),.JAL (-58,r 0)⟩,
   li 504 0x4895 5 (r 17),
   scalar 506 0xfc58e1e3 (.BTYPE (-62,r 5,r 17,.BLTU)),
   scalar 510 0xae3ff0ef (.JAL (-1310,r 1)),
   ⟨514,.compressed 0xbf6d,.C_J (-35),.JAL (-70,r 0)⟩,
   move 516 0x8552 (r 10) (r 20),
   scalar 518 0xc2bff0ef (.JAL (-982,r 1)),
   move 522 0x8552 (r 10) (r 20),
   scalar 524 0xd65ff0ef (.JAL (-668,r 1)),
   li 528 0x4501 0 (r 10),
   loadSite 530 0x6082 0 (r 1),
   loadSite 532 0x6422 1 (r 8),
   loadSite 534 0x64c2 2 (r 9),
   loadSite 536 0x6962 3 (r 18),
   loadSite 538 0x7982 4 (r 19),
   loadSite 540 0x7a22 5 (r 20),
   loadSite 542 0x7ac2 6 (r 21),
   loadSite 544 0x7b62 7 (r 22),
   loadSite 546 0x6b86 8 (r 23),
   loadSite 548 0x6c26 9 (r 24),
   loadSite 550 0x6cc6 10 (r 25),
   loadSite 552 0x6d66 11 (r 26),
   loadSite 554 0x7d86 12 (r 27),
   ⟨556,.compressed 0x6165,.C_ADDI16SP (7),.ITYPE (112,r 2,r 2,.ADDI)⟩,
   ⟨558,.compressed 0x8082,.C_JR (r 1),.JALR (0,r 1,r 0)⟩]

def image (layout : LinkLayout) := (bytes layout).map UInt8.toBitVec
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem image_bytes (layout : LinkLayout) :
    (sites layout).flatMap (·.encoding.bytes) ++ [0x59,0x71] = image layout := by
  cases layout <;> decide +kernel

theorem encoding_at {layout : LinkLayout} {s : Site} (inside : s ∈ sites layout) :
    encodingAt (image layout) s.offset = some s.encoding := by
  have h : (sites layout).all (fun p =>
      decide (encodingAt (image layout) p.offset = some p.encoding)) = true := by
    cases layout <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ inside)


private theorem decode_register (word : BitVec 5) (m : Machine) :
    (encdec_reg_backwards word).run m = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pause_enabled (m : Machine) : (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled,hartSupports,run_pure]

private theorem mul_operands (m : Machine) :
    (encdec_mul_op_backwards (Sail.BitVec.extractLsb (0x026c0333#32) 14 12)).run m =
      .ok ⟨.Low,.Signed,.Signed⟩ m := rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem decoded (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (mulExtension : (currentlyEnabled .Ext_M).run m = .ok true m)
    (zmmul : (currentlyEnabled .Ext_Zmmul).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    {layout : LinkLayout} {site : Site} (inside : site ∈ sites layout) :
    site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try clear layout
  all_goals try cases layout
  all_goals
    simp only [storeSite,move,li,cadd,loadSite,scalar,Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind,↓run_pure,decode_register,
      compressed,landingPads,pause_enabled,↓reduceIte]
    try rfl
  erw [mul_operands]
  simp only [mulExtension,zmmul]
  rfl


end Discv5.Step.RISCV64
