import ImportedProofs.Secp256k1Sign.RecordCandidate
import ImportedProofs.Secp256k1Sign.RecordSealX86_64

namespace Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
set_option maxRecDepth 35000
set_option maxHeartbeats 6000000
attribute [local irreducible] wire reference signature

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Copy.X86_64 (Grants continuation)

def successOp : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩

variable {base state work : Address} {s : Cpu} {x : Input} {sk : Vector UInt8 32}
  {sig : ByteArray} {initial : Arm64.Memory} {l : LinkLayout} {g : Grants}

theorem success_decode (l : LinkLayout) : decodeAt l 325 = some successOp := by
  cases l <;> decide +kernel

theorem success_step (live : s.ms = none) :
    let t := step successOp s
    t.rip = s.rip + 2 ∧ t.regs.rsp = s.regs.rsp ∧ t.mem = s.mem ∧ t.ms = none ∧ t.regs.rax = 0 := by
  rw [successOp,step_xor_reg_reg .d .rax .rax live]
  simp [Cpu.getReg,Value.writeView,Value.trunc,Size.mask,Regs.set,Regs.get,live]

theorem final_guard (c : Candidate initial (byteView s.mem) state work x sk sig)
    (pc : s.rip = base + 283) (live : s.ms = none) (target : canonical (base + 327) = true)
    (cursor : s.regs.rax = s.regs.r12 + BitVec.ofNat 64 (wire x sig).length) :
    let t := execute recordGuard s
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧ t.ms = none ∧ t.regs.rbx = s.regs.rbx ∧
    t.regs.r12 = s.regs.r12 ∧
    ((300 < (wire x sig).length ∧ t.rip = base + 327 ∧
        EndResult initial (byteView t.mem) state t.regs.rax x sk) ∨
     ((wire x sig).length ≤ 300 ∧ t.rip = base + 303 ∧
        t.regs.rdx = BitVec.ofNat 64 (wire x sig).length)) := by
  have bound := c.extent
  obtain ⟨ip,mem,ok,sp,ptr,_,rc,len⟩ := record_guard live pc (by omega) target cursor
  have saved := record_saved live (by rw [pc,BitVec.add_assoc];exact target)
  refine ⟨mem,sp,ok,ptr,saved,?_⟩
  split at ip
  · rename_i big
    exact .inl ⟨big,ip,rc.symm ▸ c.decline big (congrArg byteView mem)⟩
  · rename_i fit
    exact .inr ⟨Nat.le_of_not_gt fit,ip,len⟩

theorem final_commit (c : Candidate initial (byteView s.mem) state work x sk sig)
    (pc : s.rip = base + 283) (live : s.ms = none) (target : canonical (base + 327) = true)
    (cursor : s.regs.rax = s.regs.r12 + BitVec.ofNat 64 (wire x sig).length)
    (small : (wire x sig).length ≤ 300) (ptr : s.regs.rbx = state)
    (record : s.regs.r12 = work + 1808) (room : ReturnSpace state work s.regs.rsp)
    (loan : CopyLoan g ⟨work,2112⟩ ⟨state,2096⟩ (publishEntry l base (execute recordGuard s))) :
    ∃ t events, Transfer g (publishEntry l base (execute recordGuard s)) t (wire x sig) events ∧
      (step successOp t).rip = base + 327 ∧ (step successOp t).regs.rsp = s.regs.rsp ∧
      (step successOp t).ms = none ∧
      EndResult initial (byteView (step successOp t).mem) state (step successOp t).regs.rax x sk := by
  obtain ⟨mem,sp,ok,st,r12,guard⟩ := final_guard c pc live target cursor
  rcases guard with ⟨big,_⟩ | ⟨_,ip,len⟩
  · omega
  have prior : Buffer (byteView (execute recordGuard s).mem) (work+1808) (wire x sig) := by
    rw [mem];exact c.ready
  obtain ⟨t,events,done,kept⟩ := publish_run ok c.space (sp.symm ▸ room) small (st.trans ptr) len
    (r12.trans record) prior loan
  rw [mem] at kept
  obtain ⟨next,stack,same,alive,zero⟩ := success_step done.live
  refine ⟨t,events,done,?_,?_,alive,?_⟩
  · rw [next,done.pc]
    let u := execute publishArgs (execute recordGuard s)
    change (u.mem.writeSize .q (u.regs.rsp - 8#64) _).readSize .q (u.regs.rsp - 8#64) + 2 = _
    rw [Crypto.X86_64.read64_write64,BitVec.add_assoc];rfl
  · rw [stack,done.stack]
    change (execute publishArgs (execute recordGuard s)).regs.rsp - 8#64 + 8#64 = _
    rw [(publish_args ok).2.2.1,sp,BitVec.sub_add_cancel]
  · rw [same,zero];exact c.commit small kept

end Discv5.RecordBuild.X86_64
