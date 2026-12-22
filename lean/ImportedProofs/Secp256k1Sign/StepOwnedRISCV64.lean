import ImportedProofs.Secp256k1Sign.StepKeyResultRISCV64
import Equal.Discv5OwnedKeyRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

open RecordBuild.Change (window)
open OwnedKey.RISCV64 (Entry Completed)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (VirtualState TranslatedMemory)

def keyResume (u : CPU) := execute (keyPath (u.reg 10)) u

theorem owned_return (l : LinkLayout) (base : Word) (s u : CPU) (q : Word) (len : Nat)
    (pc : s.pc = base+300) (key : s.reg 10 = q) (length : s.reg 11 = BitVec.ofNat 64 len)
    (fits : len < 2^64) {layout : TranslatedMemory} {m out : RegisterMachine}
    (before : VirtualState layout m (entryState l .ownedKey base s))
    (after : VirtualState layout out u) {p : Placement}
    (bytes : ∀ i < len, (Discv5.Bucket.RISCV64.view p m).byteAt (q + BitVec.ofNat 64 i) = window s.mem.read8 q i)
    (entry : Entry p m (base + relative l .ownedKey)) {trace : List OwnedKey.RISCV64.Access}
    (done : Completed (base + relative l .ownedKey) m out trace) :
    let t := keyResume u
    t.pc = base + (if (Probe.owned q len).accepts s.mem.read8 then 348 else 530) ∧
    t.reg 10 = 3 ∧ Frame u t ∧ OwnedKey.RISCV64.ABI m out := by
  have equal := _root_.RISCV64.discv5_owned_key.equal
  have value := equal.reference _ _ _ _ _ entry done
  have abi := equal.abi _ _ _ _ _ entry done
  have link := before.regs.gprs 1
  have n := before.regs.gprs 11
  have k := before.regs.gprs 10
  have res := after.regs.gprs 10
  rw [show readGpr m 1 = (m.regs.get? .x1).map id from rfl,Option.map_id] at link
  rw [show readGpr m 11 = (m.regs.get? .x11).map id from rfl,Option.map_id] at n
  rw [show readGpr m 10 = (m.regs.get? .x10).map id from rfl,Option.map_id] at k
  rw [show readGpr out 10 = (out.regs.get? .x10).map id from rfl,Option.map_id] at res
  have ret : (entryState l .ownedKey base s).reg 1 = base + 304 := by
    simp [entryState,CPU.reg,CPU.put,CPU.advance,pc,BitVec.add_assoc]
  have sz : (entryState l .ownedKey base s).reg 11 = BitVec.ofNat 64 len := by
    rw [← length]
    simp [entryState,CPU.reg,CPU.put]
  have addr : (entryState l .ownedKey base s).reg 10 = q := by
    rw [← key]
    simp [entryState,CPU.reg,CPU.put]
  rw [ret] at link
  rw [sz] at n
  rw [addr] at k
  change m.regs.get? .x11 = some (BitVec.ofNat 64 len) at n
  change m.regs.get? .x10 = some q at k
  have back : u.pc = base + 304 := by
    have h := after.regs.pc.symm.trans abi.1
    rw [entry.linkReg] at link
    exact (Option.some.inj h).trans (Option.some.inj link)
  have same : u.reg 10 = OwnedKey.reference (window s.mem.read8 q) len := by
    have h := Option.some.inj (res.symm.trans value)
    rw [OwnedKey.RISCV64.result,OwnedKey.RISCV64.keyLength,n,Option.getD_some,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits] at h
    apply h.trans
    apply owned_eq
    intro i hi
    rw [OwnedKey.RISCV64.keyByte,OwnedKey.RISCV64.key,k,Option.getD_some]
    exact bytes i hi
  obtain ⟨ip,err,f⟩ := key_path u base back
  refine ⟨?_,err,f,abi⟩
  rw [keyResume,ip]
  simp only [Probe.accepts,same]
  rfl

theorem owned_terminates (p : Placement) (m : RegisterMachine) (base : Word)
    (entry : Entry p m base) :
    ∃ u trace, Completed base m u trace ∧ trace.length ≤ 630 := by
  obtain ⟨u,tr,done,bound,_⟩ := _root_.RISCV64.discv5_owned_key.equal.termination p m base entry
  exact ⟨u,tr,done,bound⟩

end Discv5.Step.RISCV64
