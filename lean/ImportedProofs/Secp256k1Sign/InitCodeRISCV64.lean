import Models.Discv5Init
import Models.Discv5EntrySetRISCV64
import Proofs.RISCV64LinuxRAM

namespace Discv5.Init.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding encodingAt)
open Discv5.Bucket.RISCV64 (storeSite loadSite)
open Discv5.Action.RISCV64 (move cadd scalar)
open Discv5.EntrySet.RISCV64 (li)
private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def publicKeyEdge : LinkLayout → Site
  | .linuxNode => scalar 60 0x4b5050ef (.JAL (23732,r 1))
  | .linuxRunner => scalar 60 0x015050ef (.JAL (22548,r 1))

def decompressEdge : LinkLayout → Site
  | .linuxNode => scalar 86 0x7fb050ef (.JAL (24570,r 1))
  | .linuxRunner => scalar 86 0x35b050ef (.JAL (23386,r 1))

def sites (layout : LinkLayout) : List Site :=
  [⟨0,.compressed 0x72fd,.C_LUI (-1,r 5),.UTYPE (-1,r 5,.LUI)⟩,
   scalar 2 0x72028293 (.ITYPE (1824,r 5,r 5,.ADDI)),
   cadd 6 0x9116 (r 2) (r 5),
   storeSite 8 0xe006 0 (r 1),
   storeSite 10 0xe422 1 (r 8),
   storeSite 12 0xe826 2 (r 9),
   storeSite 14 0xec4a 3 (r 18),
   storeSite 16 0xf04e 4 (r 19),
   storeSite 18 0xf452 5 (r 20),
   storeSite 20 0xf856 6 (r 21),
   storeSite 22 0xfc5a 7 (r 22),
   storeSite 24 0xe0de 8 (r 23),
   storeSite 26 0xe4e2 9 (r 24),
   storeSite 28 0xe8e6 10 (r 25),
   storeSite 30 0xecea 11 (r 26),
   storeSite 32 0xf0ee 12 (r 27),
   move 34 0x84aa (r 9) (r 10),
   move 36 0x89ae (r 19) (r 11),
   scalar 38 0x0b010913 (.ITYPE (176,r 2,r 18,.ADDI)),
   move 42 0x854a (r 10) (r 18),
   ⟨44,.compressed 0x6585,.C_LUI (1,r 11),.UTYPE (1,r 11,.LUI)⟩,
   scalar 46 0x83058593 (.ITYPE (-2000,r 11,r 11,.ADDI)),
   scalar 50 0xb8ffe0ef (.JAL (-5234,r 1)),
   move 54 0x8526 (r 10) (r 9),
   scalar 56 0x02090593 (.ITYPE (32,r 18,r 11,.ADDI)),
   publicKeyEdge layout,
   move 64 0x82aa (r 5) (r 10),
   li 66 0x4509 2 (r 10),
   scalar 68 0x0e029963 (.BTYPE (242,r 0,r 5,.BNE)),
   move 72 0x854a (r 10) (r 18),
   move 74 0x85a6 (r 11) (r 9),
   scalar 76 0x02000613 (.ITYPE (32,r 0,r 12,.ADDI)),
   scalar 80 0xb51fe0ef (.JAL (-5296,r 1)),
   ⟨84,.compressed 0x188c,.C_ADDI4SPN (c 3,28),.ITYPE (112,r 2,r 11,.ADDI)⟩,
   decompressEdge layout,
   ⟨90,.compressed 0x1888,.C_ADDI4SPN (c 2,28),.ITYPE (112,r 2,r 10,.ADDI)⟩,
   scalar 92 0x04000593 (.ITYPE (64,r 0,r 11,.ADDI)),
   scalar 96 0x04890613 (.ITYPE (72,r 18,r 12,.ADDI)),
   li 100 0x4685 1 (r 13),
   scalar 102 0xd2bfe0ef (.JAL (-4822,r 1)),
   scalar 106 0x0204b283 (.LOAD (32,r 9,r 5,false,8)),
   scalar 110 0x06593423 (.STORE (104,r 5,r 18,8)),
   ⟨114,.compressed 0x6885,.C_LUI (1,r 17),.UTYPE (1,r 17,.LUI)⟩,
   scalar 116 0x80888893 (.ITYPE (-2040,r 17,r 17,.ADDI)),
   scalar 120 0x011903b3 (.RTYPE (r 17,r 18,r 7,.ADD)),
   scalar 124 0x0704b283 (.LOAD (112,r 9,r 5,false,8)),
   scalar 128 0x0053b023 (.STORE (0,r 5,r 7,8)),
   scalar 132 0x0784b283 (.LOAD (120,r 9,r 5,false,8)),
   scalar 136 0x0053b423 (.STORE (8,r 5,r 7,8)),
   scalar 140 0x0804b283 (.LOAD (128,r 9,r 5,false,8)),
   scalar 144 0x02000313 (.ITYPE (32,r 0,r 6,.ADDI)),
   scalar 148 0x00537363 (.BTYPE (6,r 5,r 6,.BGEU)),
   move 152 0x829a (r 5) (r 6),
   scalar 154 0x0053b823 (.STORE (16,r 5,r 7,8)),
   scalar 158 0x0884b283 (.LOAD (136,r 9,r 5,false,8)),
   scalar 162 0x08000313 (.ITYPE (128,r 0,r 6,.ADDI)),
   scalar 166 0x00537363 (.BTYPE (6,r 5,r 6,.BGEU)),
   move 170 0x829a (r 5) (r 6),
   scalar 172 0x0053bc23 (.STORE (24,r 5,r 7,8)),
   scalar 176 0x0904b283 (.LOAD (144,r 9,r 5,false,8)),
   scalar 180 0x005032b3 (.RTYPE (r 5,r 0,r 5,.SLTU)),
   scalar 184 0x0253b023 (.STORE (32,r 5,r 7,8)),
   move 188 0x854a (r 10) (r 18),
   scalar 190 0x02848593 (.ITYPE (40,r 9,r 11,.ADDI)),
   scalar 194 0xddffe0ef (.JAL (-4642,r 1)),
   scalar 198 0x0484b283 (.LOAD (72,r 9,r 5,false,8)),
   scalar 202 0x08593c23 (.STORE (152,r 5,r 18,8)),
   scalar 206 0x3e828293 (.ITYPE (1000,r 5,r 5,.ADDI)),
   scalar 210 0x0a593023 (.STORE (160,r 5,r 18,8)),
   move 214 0x854a (r 10) (r 18),
   scalar 216 0xfffff597 (.UTYPE (-1,r 11,.AUIPC)),
   scalar 220 0x25858593 (.ITYPE (600,r 11,r 11,.ADDI)),
   li 224 0x4609 2 (r 12),
   scalar 226 0xfffff697 (.UTYPE (-1,r 13,.AUIPC)),
   scalar 230 0x25068693 (.ITYPE (592,r 13,r 13,.ADDI)),
   li 234 0x4709 2 (r 14),
   scalar 236 0xc25ff0ef (.JAL (-988,r 1)),
   move 240 0x854a (r 10) (r 18),
   scalar 242 0xfffff597 (.UTYPE (-1,r 11,.AUIPC)),
   scalar 246 0x25658593 (.ITYPE (598,r 11,r 11,.ADDI)),
   li 250 0x4625 9 (r 12),
   scalar 252 0x02090693 (.ITYPE (32,r 18,r 13,.ADDI)),
   scalar 256 0x02100713 (.ITYPE (33,r 0,r 14,.ADDI)),
   scalar 260 0xc0dff0ef (.JAL (-1012,r 1)),
   move 264 0x854a (r 10) (r 18),
   scalar 266 0x05048593 (.ITYPE (80,r 9,r 11,.ADDI)),
   scalar 270 0xe23ff0ef (.JAL (-478,r 1)),
   move 274 0x854a (r 10) (r 18),
   scalar 276 0xcfdff0ef (.JAL (-772,r 1)),
   ⟨280,.compressed 0xed19,.C_BNEZ (15,c 2),.BTYPE (30,r 0,r 10,.BNE)⟩,
   move 282 0x854e (r 10) (r 19),
   move 284 0x85ca (r 11) (r 18),
   ⟨286,.compressed 0x6605,.C_LUI (1,r 12),.UTYPE (1,r 12,.LUI)⟩,
   scalar 288 0x83060613 (.ITYPE (-2000,r 12,r 12,.ADDI)),
   scalar 292 0xa7dfe0ef (.JAL (-5508,r 1)),
   scalar 296 0x0003b5b7 (.UTYPE (59,r 11,.LUI)),
   scalar 300 0x66058593 (.ITYPE (1632,r 11,r 11,.ADDI)),
   scalar 304 0xa91fe0ef (.JAL (-5488,r 1)),
   li 308 0x4501 0 (r 10),
   loadSite 310 0x6082 0 (r 1),
   loadSite 312 0x6422 1 (r 8),
   loadSite 314 0x64c2 2 (r 9),
   loadSite 316 0x6962 3 (r 18),
   loadSite 318 0x7982 4 (r 19),
   loadSite 320 0x7a22 5 (r 20),
   loadSite 322 0x7ac2 6 (r 21),
   loadSite 324 0x7b62 7 (r 22),
   loadSite 326 0x6b86 8 (r 23),
   loadSite 328 0x6c26 9 (r 24),
   loadSite 330 0x6cc6 10 (r 25),
   loadSite 332 0x6d66 11 (r 26),
   loadSite 334 0x7d86 12 (r 27),
   ⟨336,.compressed 0x6285,.C_LUI (1,r 5),.UTYPE (1,r 5,.LUI)⟩,
   scalar 338 0x8e028293 (.ITYPE (-1824,r 5,r 5,.ADDI)),
   cadd 342 0x9116 (r 2) (r 5),
   ⟨344,.compressed 0x8082,.C_JR (r 1),.JALR (0,r 1,r 0)⟩]

def image (layout : LinkLayout) := (bytes layout).map UInt8.toBitVec
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem image_bytes (layout : LinkLayout) :
    (sites layout).flatMap (·.encoding.bytes) ++ [0x13,0] = image layout := by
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
theorem decoded (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    {layout : LinkLayout} {site : Site} (inside : site ∈ sites layout) :
    site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try clear layout
  all_goals try cases layout
  all_goals
    simp only [storeSite,loadSite,move,cadd,publicKeyEdge,decompressEdge,scalar,li,Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind,↓run_pure,decode_register,
      compressed,landingPads,pause_enabled,↓reduceIte]
    try rfl


end Discv5.Init.RISCV64
