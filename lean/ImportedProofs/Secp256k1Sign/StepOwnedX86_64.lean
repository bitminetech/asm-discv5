import ImportedProofs.Secp256k1Sign.StepKeyResultX86_64
import Equal.Discv5OwnedKeyX86_64
import Proofs.Discv5BucketX86_64Memory

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

open RecordBuild.Change (window)
open OwnedKey.X86_64 (Entry Completed Authority Access)
open Discv5.Bucket.X86_64 (writeN_outside read_write_word)

def keyResume (u : Cpu) := execute (keyPath u.regs.rax) u

theorem owned_return (l : LinkLayout) (base : Word) (s u : Cpu) (q : Word) (len : Nat)
    (key : s.regs.rdi = q) (length : s.regs.rsi = BitVec.ofNat 64 len)
    (fits : len < 2^64) (apart : ∀ i < len, ∀ j < 8,
      q + BitVec.ofNat 64 i ≠ s.regs.rsp - 8 + BitVec.ofNat 64 j)
    (bad : canonical (base+710) = true) (ok : canonical (base+478) = true)
    {auth : Authority} (entry : Entry auth (enter l .ownedKey base s))
    {trace : List Access} (done : Completed (enter l .ownedKey base s) u trace) :
    let t := keyResume u
    t.rip = base + (if (Probe.owned q len).accepts s.mem.read then 478 else 710) ∧
    t.regs.rax = 3 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧ t.mem = u.mem ∧
    t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
    t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
    t.flags.df = s.flags.df := by
  have equal := _root_.X86_64.discv5_owned_key.equal
  have value := equal.reference _ _ _ _ entry done
  obtain ⟨pc,sp,bx,bp,r12,r13,r14,r15,df⟩ := equal.abi _ _ _ _ entry done
  have back : u.rip = base+411 := by
    change u.rip = (s.mem.writeSize .q (s.regs.rsp-8) (base+411)).readSize .q (s.regs.rsp-8) at pc
    exact pc.trans (read_write_word _ _ _)
  have stack : u.regs.rsp = s.regs.rsp := by
    change u.regs.rsp = s.regs.rsp - 8 + 8 at sp
    rw [sp]
    bv_omega
  have same : u.regs.rax = OwnedKey.reference (window s.mem.read q) len := by
    change u.regs.rax = OwnedKey.reference
      (window (s.mem.writeSize .q (s.regs.rsp-8) (base+411)).read s.regs.rdi)
        s.regs.rsi.toNat at value
    rw [key,length,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits] at value
    apply value.trans
    apply owned_eq
    intro i hi
    unfold window
    exact writeN_outside s.mem _ _ (base+411) 8 (apart i hi)
  obtain ⟨ip,err,f⟩ := key_path u base back done.2.2 bad ok
  refine ⟨?_,err,f.live,f.stack.trans stack,f.memory,f.node.trans bx,f.tick.trans bp,
    f.events.trans r12,f.scratch.trans r13,f.actions.trans r14,f.cursor.trans r15,
    f.direction.trans df⟩
  rw [keyResume,ip]
  simp only [Probe.accepts,same]
  rfl

theorem owned_terminates (auth : Authority) (s : Cpu) (entry : Entry auth s) :
    ∃ u trace, Completed s u trace ∧ trace.length ≤ 650 := by
  obtain ⟨u,tr,done,bound,_⟩ := _root_.X86_64.discv5_owned_key.equal.termination auth s entry
  exact ⟨u,tr,done,bound⟩

end Discv5.Step.X86_64
