import ImportedProofs.Discv5PacketEncode.X86_64Rejected

namespace Discv5.PacketEncode.X86_64
open X86
open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {l : Layout} {i : Input} {s : Cpu} {targets : Children} {calls : CallWords}

def Operands (t : Cpu) (head dest key msg out flag : Val) : Prop :=
  t.regs.rbx = head ∧
  t.regs.rbp = dest ∧
  t.regs.r12 = key ∧
  t.regs.r13 = msg ∧
  t.regs.r14 = out ∧
  t.regs.r15 = flag

theorem sizing_operands (base : Val) (s : Cpu) (message cap : Val) :
    Operands (sizingState base s message cap) (s.regs.rbx) (s.regs.rbp) (s.regs.r12) (s.regs.r13) (s.regs.r14) (s.regs.r15) := by
  have total (u : Cpu) :
      Operands (totalState u message) (u.regs.rbx) (u.regs.rbp) (u.regs.r12) (u.regs.r13) (u.regs.r14) (u.regs.r15) := by
    dsimp only [totalState]
    split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have across (u : Cpu) (h k d m o f : Val) (before : Operands u h k d m o f) :
      Operands (capacityState base u cap) h k d m o f := by
    dsimp only [capacityState]
    split <;> exact before
  unfold sizingState
  split
  · exact total (headerState base s)
  · exact across _ _ _ _ _ _ _ (total (headerState base s))

theorem preflight_operands {s : Cpu} {h k d m o f : Val}
    (base n message cap : Val) (start : Operands s h k d m o f) :
    Operands (preflightState base s n message cap) h k d m o f := by
  have keep : Operands (authState base s n) h k d m o f := by
    obtain ⟨_,_,a,b,c,d',e,g⟩ := auth_preserves base s n
    obtain ⟨r,t,u,v,w,y⟩ := start
    exact ⟨a.trans r,b.trans t,c.trans u,d'.trans v,e.trans w,g.trans y⟩
  unfold preflightState
  cases authWord s.regs.r15 n with
  | none => exact keep
  | some len =>
    obtain ⟨a,b,c,d',e,g⟩ := sizing_operands base (authState base s n) message cap
    obtain ⟨r,t,u,v,w,y⟩ := keep
    exact ⟨a.trans r,b.trans t,c.trans u,d'.trans v,e.trans w,g.trans y⟩

theorem checked_operands (s : Cpu) (l : Layout) (i : Input) :
    Operands (checkedState l s i) s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rcx s.regs.r8 i.flag.toBitVec := by
  apply preflight_operands
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem accepted_run (valid : l.Valid i) (entry : SaveEntry targets calls s)
    (data : GuardInputs s i.flag.toBitVec l.recordCount
      (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes))
    {h n : Nat} (choice : l.statusChoice i = .write h n) :
    let t := checkedState l s i
    Path s.rip s (checkTrace l s i) t ∧
    Cursor s.rip calls 41 t ∧
    Operands t s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rcx s.regs.r8 i.flag.toBitVec ∧
    WriteReady t (BitVec.ofNat 64 h) (BitVec.ofNat 64 n) ∧ l.Correct i (.write h n) := by
  obtain ⟨path,next,verdict,correct⟩ := entry_contract valid entry data
  rw [choice] at next verdict correct
  exact ⟨path,next,checked_operands s l i,verdict,correct⟩

end Discv5.PacketEncode.X86_64
