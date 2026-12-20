import Models.Discv5RecordBuild
import Models.Discv5EntrySetRISCV64
import Proofs.RISCV64LinuxRAM

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding encodingAt)
open Discv5.Bucket.RISCV64 (storeSite loadSite)
open Discv5.Action.RISCV64 (move cadd scalar)
open Discv5.CandidateFind.RISCV64 (lowProduct)
open Discv5.EntrySet.RISCV64 (li addi jump)
private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def signEdge : LinkLayout → Site
  | .linuxNode => scalar 0xa6 0x71a060ef (.JAL (0x671a,r 1))
  | .linuxRunner => scalar 0xa6 0x27a060ef (.JAL (0x627a,r 1))

def sites (layout : LinkLayout) : List Site :=
  [⟨0,.compressed 0x72fd,.C_LUI (-1,r 5),.UTYPE (-1,r 5,.LUI)⟩,
   scalar 0x02 0x75028293 (.ITYPE (1872,r 5,r 5,.ADDI)), cadd 0x06 0x9116 (r 2) (r 5),
   storeSite 0x08 0xe006 0 (r 1), storeSite 0x0a 0xe422 1 (r 8), storeSite 0x0c 0xe826 2 (r 9),
   storeSite 0x0e 0xec4a 3 (r 18), storeSite 0x10 0xf04e 4 (r 19), storeSite 0x12 0xf452 5 (r 20),
   storeSite 0x14 0xf856 6 (r 21), storeSite 0x16 0xfc5a 7 (r 22), storeSite 0x18 0xe0de 8 (r 23),
   storeSite 0x1a 0xecea 11 (r 26), storeSite 0x1c 0xf0ee 12 (r 27),
   move 0x1e 0x84aa (r 9) (r 10),
   ⟨0x20,.compressed 0x1888,.C_ADDI4SPN (c 2,28),.ITYPE (112,r 2,r 10,.ADDI)⟩,
   ⟨0x22,.compressed 0x74ac,.C_LD (13,c 1,c 3),.LOAD (104,r 9,r 11,false,8)⟩,
   scalar 0x24 0xf0dfe0ef (.JAL (-0x10f4,r 1)), li 0x28 0x4981 0 (r 19),
   scalar 0x2a 0x1f04b283 (.LOAD (496,r 9,r 5,false,8)),
   scalar 0x2e 0x0259f863 (.BTYPE (48,r 5,r 19,.BGEU)),
   scalar 0x32 0x06000293 (.ITYPE (96,r 0,r 5,.ADDI)),
   scalar 0x36 0x025982b3 (.MUL (r 5,r 19,r 5,lowProduct)),
   scalar 0x3a 0x1f848313 (.ITYPE (504,r 9,r 6,.ADDI)),
   scalar 0x3e 0x00530a33 (.RTYPE (r 5,r 6,r 20,.ADD)),
   scalar 0x42 0x008a0593 (.ITYPE (8,r 20,r 11,.ADDI)),
   scalar 0x46 0x000a4603 (.LOAD (0,r 20,r 12,true,1)),
   scalar 0x4a 0xe77fe0ef (.JAL (-0x118a,r 1)),
   scalar 0x4e 0x018a0593 (.ITYPE (24,r 20,r 11,.ADDI)),
   scalar 0x52 0x001a4603 (.LOAD (1,r 20,r 12,true,1)),
   scalar 0x56 0xe6bfe0ef (.JAL (-0x1196,r 1)), addi 0x5a 0x0985 1 (r 19), jump 0x5c 0xb7f9 (-25),
   scalar 0x5e 0x07010293 (.ITYPE (112,r 2,r 5,.ADDI)),
   scalar 0x62 0x40550933 (.RTYPE (r 5,r 10,r 18,.SUB)), li 0x66 0x4511 4 (r 10),
   scalar 0x68 0x0e900893 (.ITYPE (233,r 0,r 17,.ADDI)),
   scalar 0x6c 0x0928e763 (.BTYPE (142,r 18,r 17,.BLTU)),
   scalar 0x70 0x5f010513 (.ITYPE (1520,r 2,r 10,.ADDI)), move 0x74 0x85ca (r 11) (r 18),
   scalar 0x76 0x0c000613 (.ITYPE (192,r 0,r 12,.ADDI)), scalar 0x7a 0xdf7fe0ef (.JAL (-0x120a,r 1)),
   ⟨0x7e,.compressed 0x188c,.C_ADDI4SPN (c 3,28),.ITYPE (112,r 2,r 11,.ADDI)⟩,
   move 0x80 0x864a (r 12) (r 18), scalar 0x82 0xd0ffe0ef (.JAL (-0x12f2,r 1)),
   scalar 0x86 0x5f010293 (.ITYPE (1520,r 2,r 5,.ADDI)),
   scalar 0x8a 0x405505b3 (.RTYPE (r 5,r 10,r 11,.SUB)),
   scalar 0x8e 0x5f010513 (.ITYPE (1520,r 2,r 10,.ADDI)),
   scalar 0x92 0x76010613 (.ITYPE (1888,r 2,r 12,.ADDI)), li 0x96 0x4685 1 (r 13),
   scalar 0x98 0xee9fe0ef (.JAL (-0x1118,r 1)), move 0x9c 0x8526 (r 10) (r 9),
   scalar 0x9e 0x76010593 (.ITYPE (1888,r 2,r 11,.ADDI)),
   scalar 0xa2 0x72010613 (.ITYPE (1824,r 2,r 12,.ADDI)), signEdge layout,
   li 0xaa 0x4291 4 (r 5), scalar 0xac 0x00551363 (.BTYPE (6,r 5,r 10,.BNE)),
   li 0xb0 0x4509 2 (r 10),
   ⟨0xb2,.compressed 0xe521,.C_BNEZ (36,c 2),.BTYPE (72,r 0,r 10,.BNE)⟩,
   scalar 0xb4 0x78010513 (.ITYPE (1920,r 2,r 10,.ADDI)),
   scalar 0xb8 0x04290593 (.ITYPE (66,r 18,r 11,.ADDI)),
   scalar 0xbc 0x0c000613 (.ITYPE (192,r 0,r 12,.ADDI)), scalar 0xc0 0xdb1fe0ef (.JAL (-0x1250,r 1)),
   scalar 0xc4 0x72010593 (.ITYPE (1824,r 2,r 11,.ADDI)),
   scalar 0xc8 0x04000613 (.ITYPE (64,r 0,r 12,.ADDI)), scalar 0xcc 0xdf5fe0ef (.JAL (-0x120c,r 1)),
   ⟨0xd0,.compressed 0x188c,.C_ADDI4SPN (c 3,28),.ITYPE (112,r 2,r 11,.ADDI)⟩,
   move 0xd2 0x864a (r 12) (r 18), scalar 0xd4 0xcbdfe0ef (.JAL (-0x1344,r 1)),
   scalar 0xd8 0x78010293 (.ITYPE (1920,r 2,r 5,.ADDI)),
   scalar 0xdc 0x40550633 (.RTYPE (r 5,r 10,r 12,.SUB)), li 0xe0 0x4511 4 (r 10),
   scalar 0xe2 0x12c00893 (.ITYPE (300,r 0,r 17,.ADDI)),
   scalar 0xe6 0x00c8ea63 (.BTYPE (20,r 12,r 17,.BLTU)),
   ⟨0xea,.compressed 0xfcd0,.C_SD (23,c 1,c 4),.STORE (184,r 12,r 9,8)⟩,
   scalar 0xec 0x0c048513 (.ITYPE (192,r 9,r 10,.ADDI)),
   scalar 0xf0 0x78010593 (.ITYPE (1920,r 2,r 11,.ADDI)),
   scalar 0xf4 0xc9dfe0ef (.JAL (-0x1364,r 1)), li 0xf8 0x4501 0 (r 10),
   loadSite 0xfa 0x6082 0 (r 1), loadSite 0xfc 0x6422 1 (r 8), loadSite 0xfe 0x64c2 2 (r 9),
   loadSite 0x100 0x6962 3 (r 18), loadSite 0x102 0x7982 4 (r 19), loadSite 0x104 0x7a22 5 (r 20),
   loadSite 0x106 0x7ac2 6 (r 21), loadSite 0x108 0x7b62 7 (r 22), loadSite 0x10a 0x6b86 8 (r 23),
   loadSite 0x10c 0x6d66 11 (r 26), loadSite 0x10e 0x7d86 12 (r 27),
   ⟨0x110,.compressed 0x6285,.C_LUI (1,r 5),.UTYPE (1,r 5,.LUI)⟩,
   scalar 0x112 0x8b028293 (.ITYPE (-1872,r 5,r 5,.ADDI)), cadd 0x116 0x9116 (r 2) (r 5),
   ⟨0x118,.compressed 0x8082,.C_JR (r 1),.JALR (0,r 1,r 0)⟩]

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

private theorem mul_operands (m : Machine) :
    (encdec_mul_op_backwards 0#3).run m = .ok lowProduct m := rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem decoded (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (mulExtension : (currentlyEnabled .Ext_M).run m = .ok true m)
    (zmmul : ∃ enabled, (currentlyEnabled .Ext_Zmmul).run m = .ok enabled m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    {layout : LinkLayout} {site : Site} (inside : site ∈ sites layout) :
    site.encoding.decode.run m = .ok site.instr m := by
  obtain ⟨mulAvailable,zmmul⟩ := zmmul
  simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try clear layout
  all_goals try cases layout
  all_goals
    simp only [storeSite,loadSite,move,cadd,signEdge,scalar,li,addi,jump,Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind,↓run_pure,decode_register,
      compressed,landingPads,pause_enabled,↓reduceIte]
    try rfl
  all_goals
    erw [mul_operands]
    simp only [mulExtension,zmmul,Bool.true_or,↓reduceIte,run_pure]
    rfl


end Discv5.RecordBuild.RISCV64
