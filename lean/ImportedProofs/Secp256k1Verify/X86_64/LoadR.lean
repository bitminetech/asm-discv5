import ImportedProofs.Secp256k1Verify.X86_64.SavedFrame
import ImportedProofs.Secp256k1Verify.X86_64.Publish
import ImportedProofs.Secp256k1Verify.X86_64.ScalarGrants

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.P256.ModPow.X86_64 (checked_access)
open Crypto.Kzg.FrFromDigest (digestWords)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

structure LoadedR (s t u : Cpu) : Prop where
  pc : u.rip = s.rip + 0x56#64
  live : u.ms = none
  stack : u.regs.get .rsp = s.regs.get .rsp - 888#64
  result : u.regs.get .rbp = 0#64
  output : u.regs.get .rbx = s.regs.get .rcx
  signature : u.regs.get .r14 = s.regs.get .rdx
  digest : u.regs.get .r13 = s.regs.get .rsi
  bound : u.regs.get .r15 = s.rip + 0x1830#64
  memory : u.mem = t.mem
  scalar : words u = digestWords (byteView t.mem) (s.regs.get .rdx)

def afterDispatch (t : Cpu) : Cpu := execute dispatch t
def cleared (t : Cpu) : Cpu := step clearResult (afterDispatch t)
def loadedR (t : Cpu) : Cpu := execute (readBE4 .r14 0 3) (cleared t)

def rPrefixTrace (t : Cpu) :=
  (parentTrace dispatch t ++ parentTrace [clearResult] (afterDispatch t)) ++
    parentTrace (readBE4 .r14 0 3) (cleared t)

theorem Entry.read_r_stage {s t : Cpu} {a : Authority} (h : Entry s a)
    (ret : LiftReturned s t) (goodKey : t.regs.get .rax = 0#64)
    (text : loaded instructions s.rip t) :
    LinkedReplay (family s.rip) a t (rPrefixTrace t) (loadedR t) ∧ LoadedR s t (loadedR t) := by
  let dispatched := afterDispatch t
  let clear := cleared t
  let load := loadedR t
  have d : Dispatched s.rip t dispatched := dispatch_effect ret.pc ret.live (h.near 0x45b (by decide))
  have dpc : dispatched.rip = s.rip + 0x39#64 := by rw [d.pc, goodKey]; rfl
  obtain ⟨cRegs, cMem, cPC, cLive⟩ := clear_effect dispatched d.live
  change clear.regs = _ at cRegs
  change clear.mem = _ at cMem
  change clear.rip = _ at cPC
  change clear.ms = _ at cLive
  have loc : clear.rip = s.rip + 0x3b#64 := by rw [cPC, dpc, BitVec.add_assoc]; rfl
  have ptr : clear.regs.get .r14 = s.regs.get .rdx := by
    rw [cRegs, Regs.get_set_ne _ _ _ _ (by decide), d.regs, ret.savedSignature]
  have rd : LoadedWords clear load .r14 0 3 := read_be cLive _ _ _ (by decide) (by decide) (by decide)
  have code := h.executable .verify
  have dispatchData : DataGrants a dispatch t :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have path1 := dispatch_replay ret.pc ret.live (h.near 0x45b (by decide)) text
    ⟨code.code, code.separate⟩ dispatchData
  have clearData : DataGrants a [clearResult] dispatched := ⟨⟨[], rfl, by simp⟩, trivial⟩
  have path2 := path_replay clear_site dpc (path1.keeps_code code text)
    ⟨code.code, code.separate⟩ clearData cLive
  have inputData : DataGrants a (readBE4 .r14 0 3) clear := by
    apply load_be_grants cLive .r14 0 3 (by decide) (by decide) (by decide)
    intro j hj p member
    rw [ptr] at member
    have limit : j + 8 ≤ 64 := by
      simp only [Nat.zero_add, List.mem_cons, List.not_mem_nil, or_false] at hj
      omega
    exact checked_access false h.signatureRead.extent h.signatureRead.read j 8 limit p member
  have path3 := path_replay read_r_code loc ((path1.append path2).keeps_code code text)
    ⟨code.code, code.separate⟩ inputData (rd.live.trans cLive)
  refine ⟨(path1.append path2).append path3, ?_⟩
  refine ⟨?_, rd.live.trans cLive, ?_, ?_, ?_, ?_, ?_, ?_, rd.mem.trans (cMem.trans d.memory), ?_⟩
  · rw [rd.rip, loc, BitVec.add_assoc]
    rfl
  · rw [rd.other .rsp (by decide) (by decide) (by decide) (by decide), cRegs,
      Regs.get_set_ne _ _ _ _ (by decide), d.regs, ret.stack]
  · rw [rd.other .rbp (by decide) (by decide) (by decide) (by decide), cRegs, Regs.get_set_same]
    rfl
  · rw [rd.other .rbx (by decide) (by decide) (by decide) (by decide), cRegs,
      Regs.get_set_ne _ _ _ _ (by decide), d.regs, ret.savedOutput]
  · exact (rd.other .r14 (by decide) (by decide) (by decide) (by decide)).trans ptr
  · rw [rd.other .r13 (by decide) (by decide) (by decide) (by decide), cRegs,
      Regs.get_set_ne _ _ _ _ (by decide), d.regs, ret.savedHash]
  · rw [rd.other .r15 (by decide) (by decide) (by decide) (by decide), cRegs,
      Regs.get_set_ne _ _ _ _ (by decide), d.regs, ret.orderPointer]
  · rw [rd.value, ptr, cMem, d.memory, BitVec.add_zero]

end Discv5.Imported.Secp256k1Verify.X86_64
