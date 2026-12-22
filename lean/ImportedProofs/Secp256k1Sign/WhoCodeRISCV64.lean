import Models.Discv5OnWhoareyouImage
import Models.Discv5EntrySetRISCV64
import Proofs.RISCV64LinuxRAM

namespace Discv5.OnWhoareyou.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding encodingAt)
open Discv5.Bucket.RISCV64 (storeSite loadSite)
open Discv5.Action.RISCV64 (move cadd scalar)
open Discv5.EntrySet.RISCV64 (li)
private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def publicKeyEdge : LinkLayout → Site
  | .linuxNode => scalar 102 0x21b030ef (.JAL (14874,r 1))
  | .linuxRunner => scalar 102 0x57a030ef (.JAL (13690,r 1))

def sites (layout : LinkLayout) : List Site :=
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
   move 28 0x8d2a (r 26) (r 10),
   scalar 30 0x098d0593 (.ITYPE (152,r 26,r 11,.ADDI)),
   scalar 34 0xa6efe0ef (.JAL (-7570,r 1)),
   scalar 38 0x1c050c63 (.BTYPE (472,r 0,r 10,.BEQ)),
   move 42 0x84aa (r 9) (r 10),
   scalar 44 0x07c4c283 (.LOAD (124,r 9,r 5,true,1)),
   li 48 0x4885 1 (r 17),
   scalar 50 0x1d129663 (.BTYPE (460,r 17,r 5,.BNE)),
   scalar 54 0x008d3903 (.LOAD (8,r 26,r 18,false,8)),
   scalar 58 0x2b0d0a93 (.ITYPE (688,r 26,r 21,.ADDI)),
   move 62 0x854a (r 10) (r 18),
   ⟨64,.compressed 0x688d,.C_LUI (3,r 17),.UTYPE (3,r 17,.LUI)⟩,
   scalar 66 0x32888893 (.ITYPE (808,r 17,r 17,.ADDI)),
   scalar 70 0x011d05b3 (.RTYPE (r 17,r 26,r 11,.ADD)),
   scalar 74 0x02000613 (.ITYPE (32,r 0,r 12,.ADDI)),
   scalar 78 0xb43fc0ef (.JAL (-13502,r 1)),
   ⟨82,.compressed 0x688d,.C_LUI (3,r 17),.UTYPE (3,r 17,.LUI)⟩,
   scalar 84 0x32888893 (.ITYPE (808,r 17,r 17,.ADDI)),
   scalar 88 0x011d0533 (.RTYPE (r 17,r 26,r 10,.ADD)),
   ⟨92,.compressed 0x688d,.C_LUI (3,r 17),.UTYPE (3,r 17,.LUI)⟩,
   scalar 94 0x34888893 (.ITYPE (840,r 17,r 17,.ADDI)),
   scalar 98 0x011d05b3 (.RTYPE (r 17,r 26,r 11,.ADD)),
   publicKeyEdge layout,
   scalar 106 0x18051a63 (.BTYPE (404,r 0,r 10,.BNE)),
   ⟨110,.compressed 0x688d,.C_LUI (3,r 17),.UTYPE (3,r 17,.LUI)⟩,
   scalar 112 0xb0888893 (.ITYPE (-1272,r 17,r 17,.ADDI)),
   scalar 116 0x011d0533 (.RTYPE (r 17,r 26,r 10,.ADD)),
   scalar 120 0x04890593 (.ITYPE (72,r 18,r 11,.ADDI)),
   scalar 124 0x02000613 (.ITYPE (32,r 0,r 12,.ADDI)),
   scalar 128 0x8b1fc0ef (.JAL (-14160,r 1)),
   move 132 0x85a6 (r 11) (r 9),
   scalar 134 0x02000613 (.ITYPE (32,r 0,r 12,.ADDI)),
   scalar 138 0x8a7fc0ef (.JAL (-14170,r 1)),
   ⟨142,.compressed 0x688d,.C_LUI (3,r 17),.UTYPE (3,r 17,.LUI)⟩,
   scalar 144 0x32888893 (.ITYPE (808,r 17,r 17,.ADDI)),
   scalar 148 0x011d0533 (.RTYPE (r 17,r 26,r 10,.ADD)),
   scalar 152 0x02048593 (.ITYPE (32,r 9,r 11,.ADDI)),
   move 156 0x8656 (r 12) (r 21),
   ⟨158,.compressed 0x688d,.C_LUI (3,r 17),.UTYPE (3,r 17,.LUI)⟩,
   scalar 160 0xb0888893 (.ITYPE (-1272,r 17,r 17,.ADDI)),
   scalar 164 0x011d06b3 (.RTYPE (r 17,r 26,r 13,.ADD)),
   ⟨168,.compressed 0x688d,.C_LUI (3,r 17),.UTYPE (3,r 17,.LUI)⟩,
   scalar 170 0x30888893 (.ITYPE (776,r 17,r 17,.ADDI)),
   scalar 174 0x011d0733 (.RTYPE (r 17,r 26,r 14,.ADD)),
   scalar 178 0xf6efd0ef (.JAL (-10386,r 1)),
   scalar 182 0x14051463 (.BTYPE (328,r 0,r 10,.BNE)),
   scalar 186 0x4b0d0993 (.ITYPE (1200,r 26,r 19,.ADDI)),
   move 190 0x854a (r 10) (r 18),
   move 192 0x85d6 (r 11) (r 21),
   ⟨194,.compressed 0x688d,.C_LUI (3,r 17),.UTYPE (3,r 17,.LUI)⟩,
   scalar 196 0x34888893 (.ITYPE (840,r 17,r 17,.ADDI)),
   scalar 200 0x011d0633 (.RTYPE (r 17,r 26,r 12,.ADD)),
   move 204 0x86a6 (r 13) (r 9),
   scalar 206 0x06098713 (.ITYPE (96,r 19,r 14,.ADDI)),
   scalar 210 0x89ffd0ef (.JAL (-10082,r 1)),
   scalar 214 0x12051463 (.BTYPE (296,r 0,r 10,.BNE)),
   scalar 218 0x0a098513 (.ITYPE (160,r 19,r 10,.ADDI)),
   ⟨222,.compressed 0x688d,.C_LUI (3,r 17),.UTYPE (3,r 17,.LUI)⟩,
   scalar 224 0x34888893 (.ITYPE (840,r 17,r 17,.ADDI)),
   scalar 228 0x011d05b3 (.RTYPE (r 17,r 26,r 11,.ADD)),
   scalar 232 0x02100613 (.ITYPE (33,r 0,r 12,.ADDI)),
   scalar 236 0x845fc0ef (.JAL (-14268,r 1)),
   move 240 0x856a (r 10) (r 26),
   move 242 0x85a6 (r 11) (r 9),
   scalar 244 0x04848613 (.ITYPE (72,r 9,r 12,.ADDI)),
   ⟨248,.compressed 0x688d,.C_LUI (3,r 17),.UTYPE (3,r 17,.LUI)⟩,
   scalar 250 0x30888893 (.ITYPE (776,r 17,r 17,.ADDI)),
   scalar 254 0x011d06b3 (.RTYPE (r 17,r 26,r 13,.ADD)),
   ⟨258,.compressed 0x688d,.C_LUI (3,r 17),.UTYPE (3,r 17,.LUI)⟩,
   scalar 260 0x31888893 (.ITYPE (792,r 17,r 17,.ADDI)),
   scalar 264 0x011d0733 (.RTYPE (r 17,r 26,r 14,.ADD)),
   scalar 268 0xfe5fd0ef (.JAL (-8220,r 1)),
   move 272 0x8a2a (r 20) (r 10),
   li 274 0x4285 1 (r 5),
   scalar 276 0x065a3423 (.STORE (104,r 5,r 20,8)),
   li 280 0x4289 2 (r 5),
   scalar 282 0x0259b023 (.STORE (32,r 5,r 19,8)),
   move 286 0x854a (r 10) (r 18),
   move 288 0x85ce (r 11) (r 19),
   li 290 0x4641 16 (r 12),
   scalar 292 0xa6dfc0ef (.JAL (-13716,r 1)),
   scalar 296 0x02898513 (.ITYPE (40,r 19,r 10,.ADDI)),
   scalar 300 0x04890593 (.ITYPE (72,r 18,r 11,.ADDI)),
   scalar 304 0x02000613 (.ITYPE (32,r 0,r 12,.ADDI)),
   scalar 308 0xffcfc0ef (.JAL (-14340,r 1)),
   scalar 312 0x01098513 (.ITYPE (16,r 19,r 10,.ADDI)),
   li 316 0x4585 1 (r 11),
   li 318 0x4611 4 (r 12),
   scalar 320 0x8b1fc0ef (.JAL (-14160,r 1)),
   move 324 0x854a (r 10) (r 18),
   scalar 326 0x01498593 (.ITYPE (20,r 19,r 11,.ADDI)),
   li 330 0x4621 8 (r 12),
   scalar 332 0xa45fc0ef (.JAL (-13756,r 1)),
   scalar 336 0x0c898313 (.ITYPE (200,r 19,r 6,.ADDI)),
   scalar 340 0x00033823 (.STORE (16,r 0,r 6,8)),
   scalar 344 0x14400893 (.ITYPE (324,r 0,r 17,.ADDI)),
   scalar 348 0x01133023 (.STORE (0,r 17,r 6,8)),
   li 352 0x48e1 24 (r 17),
   scalar 354 0x01133423 (.STORE (8,r 17,r 6,8)),
   scalar 358 0x0e0d3283 (.LOAD (224,r 26,r 5,false,8)),
   scalar 362 0x06893303 (.LOAD (104,r 18,r 6,false,8)),
   scalar 366 0x0062fc63 (.BTYPE (24,r 6,r 5,.BGEU)),
   scalar 370 0x0b893603 (.LOAD (184,r 18,r 12,false,8)),
   scalar 374 0x0cc9bc23 (.STORE (216,r 12,r 19,8)),
   scalar 378 0x0e098513 (.ITYPE (224,r 19,r 10,.ADDI)),
   scalar 382 0x0c090593 (.ITYPE (192,r 18,r 11,.ADDI)),
   scalar 386 0xfaefc0ef (.JAL (-14418,r 1)),
   move 390 0x856a (r 10) (r 26),
   move 392 0x85a6 (r 11) (r 9),
   scalar 394 0xc77fe0ef (.JAL (-5002,r 1)),
   ⟨398,.compressed 0x6889,.C_LUI (2,r 17),.UTYPE (2,r 17,.LUI)⟩,
   scalar 400 0xa7888893 (.ITYPE (-1416,r 17,r 17,.ADDI)),
   scalar 404 0x011d0333 (.RTYPE (r 17,r 26,r 6,.ADD)),
   scalar 408 0x00033823 (.STORE (16,r 0,r 6,8)),
   scalar 412 0x51800893 (.ITYPE (1304,r 0,r 17,.ADDI)),
   scalar 416 0x01133023 (.STORE (0,r 17,r 6,8)),
   li 420 0x48e1 24 (r 17),
   scalar 422 0x01133423 (.STORE (8,r 17,r 6,8)),
   move 426 0x854e (r 10) (r 19),
   move 428 0x85a6 (r 11) (r 9),
   scalar 430 0x048a0613 (.ITYPE (72,r 20,r 12,.ADDI)),
   ⟨434,.compressed 0x6885,.C_LUI (1,r 17),.UTYPE (1,r 17,.LUI)⟩,
   scalar 436 0x56088893 (.ITYPE (1376,r 17,r 17,.ADDI)),
   scalar 440 0x011d06b3 (.RTYPE (r 17,r 26,r 13,.ADD)),
   ⟨444,.compressed 0x6889,.C_LUI (2,r 17),.UTYPE (2,r 17,.LUI)⟩,
   scalar 446 0xa7888893 (.ITYPE (-1416,r 17,r 17,.ADDI)),
   scalar 450 0x011d0733 (.RTYPE (r 17,r 26,r 14,.ADD)),
   scalar 454 0xbfafd0ef (.JAL (-11270,r 1)),
   ⟨458,.compressed 0xe915,.C_BNEZ (26,c 2),.BTYPE (52,r 0,r 10,.BNE)⟩,
   move 460 0x856a (r 10) (r 26),
   scalar 462 0x04848593 (.ITYPE (72,r 9,r 11,.ADDI)),
   scalar 466 0xd9ffd0ef (.JAL (-8802,r 1)),
   scalar 470 0x07048513 (.ITYPE (112,r 9,r 10,.ADDI)),
   scalar 474 0x01098593 (.ITYPE (16,r 19,r 11,.ADDI)),
   li 478 0x4631 12 (r 12),
   scalar 480 0xf50fc0ef (.JAL (-14512,r 1)),
   li 484 0x4289 2 (r 5),
   scalar 486 0x06548e23 (.STORE (124,r 5,r 9,1)),
   scalar 490 0x018d3283 (.LOAD (24,r 26,r 5,false,8)),
   scalar 494 0x3e828293 (.ITYPE (1000,r 5,r 5,.ADDI)),
   scalar 498 0x0854b023 (.STORE (128,r 5,r 9,8)),
   move 502 0x856a (r 10) (r 26),
   move 504 0x85a6 (r 11) (r 9),
   scalar 506 0x026000ef (.JAL (38,r 1)),
   loadSite 510 0x6082 0 (r 1),
   loadSite 512 0x6422 1 (r 8),
   loadSite 514 0x64c2 2 (r 9),
   loadSite 516 0x6962 3 (r 18),
   loadSite 518 0x7982 4 (r 19),
   loadSite 520 0x7a22 5 (r 20),
   loadSite 522 0x7ac2 6 (r 21),
   loadSite 524 0x7b62 7 (r 22),
   loadSite 526 0x6b86 8 (r 23),
   loadSite 528 0x6c26 9 (r 24),
   loadSite 530 0x6cc6 10 (r 25),
   loadSite 532 0x6d66 11 (r 26),
   loadSite 534 0x7d86 12 (r 27),
   ⟨536,.compressed 0x6165,.C_ADDI16SP (7),.ITYPE (112,r 2,r 2,.ADDI)⟩,
   ⟨538,.compressed 0x8082,.C_JR (r 1),.JALR (0,r 1,r 0)⟩]

def image (layout : LinkLayout) := (bytes layout).map UInt8.toBitVec
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem image_bytes (layout : LinkLayout) :
    (sites layout).flatMap (·.encoding.bytes) ++ [0x13,0x00] = image layout := by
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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem wrapperDecoded (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    {layout : LinkLayout} {site : Site} (inside : site ∈ sites layout) :
    site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try clear layout
  all_goals try cases layout
  all_goals
    simp only [storeSite,move,li,loadSite,publicKeyEdge,scalar,Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind,↓run_pure,decode_register,
      compressed,landingPads,pause_enabled,↓reduceIte]
    try rfl


end Discv5.OnWhoareyou.RISCV64
