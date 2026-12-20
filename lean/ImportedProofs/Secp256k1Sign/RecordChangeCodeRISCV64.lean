import Models.Discv5RecordChange
import Models.Discv5EntrySetRISCV64
import Proofs.RISCV64LinuxRAM

namespace Discv5.RecordChange.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding encodingAt)
open Discv5.Bucket.RISCV64 (storeSite loadSite)
open Discv5.Action.RISCV64 (move scalar)
open Discv5.EntrySet.RISCV64 (li addi jump)
private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def sites : List Site :=
  [⟨0,.compressed 0x7159,.C_ADDI16SP (-7),.ITYPE (-112,r 2,r 2,.ADDI)⟩,
   storeSite 2 0xe006 0 (r 1), storeSite 4 0xe422 1 (r 8), storeSite 6 0xe826 2 (r 9),
   storeSite 8 0xec4a 3 (r 18), storeSite 10 0xf04e 4 (r 19), storeSite 12 0xf452 5 (r 20),
   storeSite 14 0xf856 6 (r 21), storeSite 16 0xfc5a 7 (r 22), storeSite 18 0xe0de 8 (r 23),
   storeSite 20 0xe4e2 9 (r 24), storeSite 22 0xe8e6 10 (r 25), storeSite 24 0xecea 11 (r 26),
   storeSite 26 0xf0ee 12 (r 27), move 28 0x8d2a (r 26) (r 10), move 30 0x84ae (r 9) (r 11),
   scalar 32 0x008d3903 (.LOAD (8,r 26,r 18,false,8)),
   ⟨36,.compressed 0x688d,.C_LUI (3,r 17),.UTYPE (3,r 17,.LUI)⟩,
   scalar 38 0xb0888893 (.ITYPE (-1272,r 17,r 17,.ADDI)),
   scalar 42 0x011d09b3 (.RTYPE (r 17,r 26,r 19,.ADD)),
   move 46 0x854e (r 10) (r 19), scalar 48 0x1f090593 (.ITYPE (496,r 18,r 11,.ADDI)),
   scalar 52 0x60800613 (.ITYPE (1544,r 0,r 12,.ADDI)),
   scalar 56 0xae8fc0ef (.JAL (-0x3d18,r 1)),
   scalar 60 0x0084b283 (.LOAD (8,r 9,r 5,false,8)), li 64 0x4891 4 (r 17),
   scalar 66 0x01129863 (.BTYPE (16,r 17,r 5,.BNE)),
   move 70 0x854a (r 10) (r 18), scalar 72 0x01048593 (.ITYPE (16,r 9,r 11,.ADDI)),
   scalar 76 0xe64fd0ef (.JAL (-0x299c,r 1)), jump 80 0xa811 10,
   move 82 0x854a (r 10) (r 18), scalar 84 0x01848593 (.ITYPE (24,r 9,r 11,.ADDI)),
   ⟨88,.compressed 0x6890,.C_LD (2,c 1,c 4),.LOAD (16,r 9,r 12,false,8)⟩,
   scalar 90 0x03048693 (.ITYPE (48,r 9,r 13,.ADDI)),
   ⟨94,.compressed 0x7498,.C_LD (5,c 1,c 6),.LOAD (40,r 9,r 14,false,8)⟩,
   scalar 96 0xc30fd0ef (.JAL (-0x2bd0,r 1)),
   ⟨100,.compressed 0xe11d,.C_BNEZ (19,c 2),.BTYPE (38,r 0,r 10,.BNE)⟩,
   scalar 102 0x06893283 (.LOAD (104,r 18,r 5,false,8)), addi 106 0x0285 1 (r 5),
   scalar 108 0x06593423 (.STORE (104,r 5,r 18,8)), move 112 0x854a (r 10) (r 18),
   scalar 114 0xd1efd0ef (.JAL (-0x2ae2,r 1)),
   ⟨118,.compressed 0xe509,.C_BNEZ (5,c 2),.BTYPE (10,r 0,r 10,.BNE)⟩,
   move 120 0x856a (r 10) (r 26), scalar 122 0xe16fe0ef (.JAL (-0x19ea,r 1)),
   jump 126 0xa829 13, scalar 128 0x06893283 (.LOAD (104,r 18,r 5,false,8)),
   addi 132 0x12fd (-1) (r 5), scalar 134 0x06593423 (.STORE (104,r 5,r 18,8)),
   scalar 138 0x1f090513 (.ITYPE (496,r 18,r 10,.ADDI)), move 142 0x85ce (r 11) (r 19),
   scalar 144 0x60800613 (.ITYPE (1544,r 0,r 12,.ADDI)),
   scalar 148 0xa8cfc0ef (.JAL (-0x3d74,r 1)),
   loadSite 152 0x6082 0 (r 1), loadSite 154 0x6422 1 (r 8), loadSite 156 0x64c2 2 (r 9),
   loadSite 158 0x6962 3 (r 18), loadSite 160 0x7982 4 (r 19), loadSite 162 0x7a22 5 (r 20),
   loadSite 164 0x7ac2 6 (r 21), loadSite 166 0x7b62 7 (r 22), loadSite 168 0x6b86 8 (r 23),
   loadSite 170 0x6c26 9 (r 24), loadSite 172 0x6cc6 10 (r 25), loadSite 174 0x6d66 11 (r 26),
   loadSite 176 0x7d86 12 (r 27),
   ⟨178,.compressed 0x6165,.C_ADDI16SP 7,.ITYPE (112,r 2,r 2,.ADDI)⟩,
   ⟨180,.compressed 0x8082,.C_JR (r 1),.JALR (0,r 1,r 0)⟩]

def image := bytes.map UInt8.toBitVec
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem image_bytes :
    sites.flatMap (·.encoding.bytes) ++ [0x13,0] = image := by
  decide +kernel

theorem encoding_at {s : Site} (inside : s ∈ sites) :
    encodingAt image s.offset = some s.encoding := by
  have h : sites.all (fun p =>
      decide (encodingAt image p.offset = some p.encoding)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ inside)

private theorem decode_register (word : BitVec 5) (m : Machine) :
    (encdec_reg_backwards word).run m = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pause_enabled (m : Machine) : (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled,hartSupports,run_pure]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem decoded (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    {site : Site} (inside : site ∈ sites) :
    site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [storeSite,loadSite,move,scalar,li,addi,jump,Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind,↓run_pure,decode_register,
      compressed,landingPads,pause_enabled,↓reduceIte]
    try rfl

end Discv5.RecordChange.RISCV64
