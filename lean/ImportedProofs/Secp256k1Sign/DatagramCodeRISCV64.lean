import Models.Discv5OnDatagramImage
import Models.Discv5EntrySetRISCV64
import Proofs.RISCV64LinuxRAM

namespace Discv5.OnDatagram.RISCV64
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
   move 28 0x8d2a (r 26) (r 10),
   move 30 0x84ae (r 9) (r 11),
   scalar 32 0x020d0513 (.ITYPE (32,r 26,r 10,.ADDI)),
   scalar 36 0x01048593 (.ITYPE (16,r 9,r 11,.ADDI)),
   scalar 40 0x02000613 (.ITYPE (32,r 0,r 12,.ADDI)),
   scalar 44 0xc84fc0ef (.JAL (-15228,r 1)),
   scalar 48 0x028d3283 (.LOAD (40,r 26,r 5,false,8)),
   li 52 0x4891 4 (r 17),
   scalar 54 0x01129663 (.BTYPE (12,r 17,r 5,.BNE)),
   scalar 58 0x020d2a23 (.STORE (52,r 0,r 26,4)),
   scalar 62 0x020d3c23 (.STORE (56,r 0,r 26,8)),
   ⟨66,.compressed 0x6889,.C_LUI (2,r 17),.UTYPE (2,r 17,.LUI)⟩,
   scalar 68 0xf9088893 (.ITYPE (-112,r 17,r 17,.ADDI)),
   scalar 72 0x011d0933 (.RTYPE (r 17,r 26,r 18,.ADD)),
   scalar 76 0x0304b283 (.LOAD (48,r 9,r 5,false,8)),
   scalar 80 0x00593823 (.STORE (16,r 5,r 18,8)),
   scalar 84 0x51800893 (.ITYPE (1304,r 0,r 17,.ADDI)),
   scalar 88 0x01193023 (.STORE (0,r 17,r 18,8)),
   li 92 0x48e1 24 (r 17),
   scalar 94 0x01193423 (.STORE (8,r 17,r 18,8)),
   scalar 98 0x01890513 (.ITYPE (24,r 18,r 10,.ADDI)),
   scalar 102 0x03848593 (.ITYPE (56,r 9,r 11,.ADDI)),
   ⟨106,.compressed 0x7890,.C_LD (6,c 1,c 4),.LOAD (48,r 9,r 12,false,8)⟩,
   scalar 108 0xc44fc0ef (.JAL (-15292,r 1)),
   move 112 0x854a (r 10) (r 18),
   scalar 114 0x008d3283 (.LOAD (8,r 26,r 5,false,8)),
   scalar 118 0x04828593 (.ITYPE (72,r 5,r 11,.ADDI)),
   scalar 122 0x088d0613 (.ITYPE (136,r 26,r 12,.ADDI)),
   scalar 126 0xdd3fc0ef (.JAL (-12846,r 1)),
   ⟨130,.compressed 0xed1d,.C_BNEZ (31,c 2),.BTYPE (62,r 0,r 10,.BNE)⟩,
   ⟨132,.compressed 0x6885,.C_LUI (1,r 17),.UTYPE (1,r 17,.LUI)⟩,
   scalar 134 0x56088893 (.ITYPE (1376,r 17,r 17,.ADDI)),
   scalar 138 0x011d0333 (.RTYPE (r 17,r 26,r 6,.ADD)),
   scalar 142 0x00033823 (.STORE (16,r 0,r 6,8)),
   scalar 146 0x51800893 (.ITYPE (1304,r 0,r 17,.ADDI)),
   scalar 150 0x01133023 (.STORE (0,r 17,r 6,8)),
   li 154 0x48e1 24 (r 17),
   scalar 156 0x01133423 (.STORE (8,r 17,r 6,8)),
   scalar 160 0x0a8d3983 (.LOAD (168,r 26,r 19,false,8)),
   move 164 0x856a (r 10) (r 26),
   scalar 166 0x00099563 (.BTYPE (10,r 0,r 19,.BNE)),
   scalar 170 0xa17ff0ef (.JAL (-1514,r 1)),
   ⟨174,.compressed 0xa809,.C_J (9),.JAL (18,r 0)⟩,
   li 176 0x4885 1 (r 17),
   scalar 178 0x01199563 (.BTYPE (10,r 17,r 19,.BNE)),
   scalar 182 0xacbff0ef (.JAL (-1334,r 1)),
   ⟨186,.compressed 0xa019,.C_J (3),.JAL (6,r 0)⟩,
   scalar 188 0xda5ff0ef (.JAL (-604,r 1)),
   loadSite 192 0x6082 0 (r 1),
   loadSite 194 0x6422 1 (r 8),
   loadSite 196 0x64c2 2 (r 9),
   loadSite 198 0x6962 3 (r 18),
   loadSite 200 0x7982 4 (r 19),
   loadSite 202 0x7a22 5 (r 20),
   loadSite 204 0x7ac2 6 (r 21),
   loadSite 206 0x7b62 7 (r 22),
   loadSite 208 0x6b86 8 (r 23),
   loadSite 210 0x6c26 9 (r 24),
   loadSite 212 0x6cc6 10 (r 25),
   loadSite 214 0x6d66 11 (r 26),
   loadSite 216 0x7d86 12 (r 27),
   ⟨218,.compressed 0x6165,.C_ADDI16SP (7),.ITYPE (112,r 2,r 2,.ADDI)⟩,
   ⟨220,.compressed 0x8082,.C_JR (r 1),.JALR (0,r 1,r 0)⟩]

def image (layout : LinkLayout) := (bytes layout).map UInt8.toBitVec
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem image_bytes (layout : LinkLayout) :
    (sites layout).flatMap (·.encoding.bytes) ++ [0x01,0x00] = image layout := by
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
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try clear layout
  all_goals try cases layout
  all_goals
    simp only [storeSite,move,li,loadSite,scalar,Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind,↓run_pure,decode_register,
      compressed,landingPads,pause_enabled,↓reduceIte]
    try rfl


end Discv5.OnDatagram.RISCV64
