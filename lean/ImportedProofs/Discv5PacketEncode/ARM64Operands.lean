import ImportedProofs.Discv5PacketEncode.ARM64Rejected

namespace Discv5.PacketEncode.ARM64
open Arm64
open Discv5.Bucket.ARM64 (pushed continuation slot stack)

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {l : Layout} {i : Input} {s : State} {targets : Children} {calls : CallWords}

def Operands (t : State) (head dest key msg out flag : Addr) : Prop :=
  t.readReg64 (.gpr 19) = head ∧
  t.readReg64 (.gpr 20) = dest ∧
  t.readReg64 (.gpr 21) = key ∧
  t.readReg64 (.gpr 22) = msg ∧
  t.readReg64 (.gpr 23) = out ∧
  t.readReg64 (.gpr 24) = flag

theorem sizing_operands (base : Addr) (s : State) (message cap : Addr) :
    Operands (sizingState base s message cap) (s.readReg64 (.gpr 19)) (s.readReg64 (.gpr 20)) (s.readReg64 (.gpr 21)) (s.readReg64 (.gpr 22)) (s.readReg64 (.gpr 23)) (s.readReg64 (.gpr 24)) := by
  have total (u : State) :
      Operands (totalState u message) (u.readReg64 (.gpr 19)) (u.readReg64 (.gpr 20)) (u.readReg64 (.gpr 21)) (u.readReg64 (.gpr 22)) (u.readReg64 (.gpr 23)) (u.readReg64 (.gpr 24)) := by
    dsimp only [totalState]
    split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have across (u : State) (h k d m o f : Addr) (before : Operands u h k d m o f) :
      Operands (capacityState base u cap) h k d m o f := by
    dsimp only [capacityState]
    split <;> exact before
  unfold sizingState
  split
  · exact total (headerState base s)
  · exact across _ _ _ _ _ _ _ (total (headerState base s))

theorem preflight_operands {s : State} {h k d m o f : Addr}
    (base n message cap : Addr) (start : Operands s h k d m o f) :
    Operands (preflightState base s n message cap) h k d m o f := by
  have keep : Operands (authState base s n) h k d m o f := by
    obtain ⟨_,_,_,a,b,c,d',e,g⟩ := auth_preserves base s n
    obtain ⟨r,t,u,v,w,y⟩ := start
    exact ⟨a.trans r,b.trans t,c.trans u,d'.trans v,e.trans w,g.trans y⟩
  unfold preflightState
  cases authWord (s.readReg64 (.gpr 24)) n with
  | none => exact keep
  | some len =>
    obtain ⟨a,b,c,d',e,g⟩ := sizing_operands base (authState base s n) message cap
    obtain ⟨r,t,u,v,w,y⟩ := keep
    exact ⟨a.trans r,b.trans t,c.trans u,d'.trans v,e.trans w,g.trans y⟩

theorem checked_operands (s : State) (l : Layout) (i : Input) :
    Operands (checkedState l s i) (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) (s.readReg64 .x3) (s.readReg64 .x4) i.flag.toBitVec := by
  apply preflight_operands
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem accepted_run (valid : l.Valid i) (entry : SaveEntry targets calls s)
    (data : GuardInputs s i.flag.toBitVec l.recordCount
      (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes))
    {h n : Nat} (choice : l.statusChoice i = .write h n) :
    let t := checkedState l s i
    Path s.pc calls s (checkTrace targets l s i) t ∧
    Cursor s.pc calls 43 t ∧
    Operands t (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2)
      (s.readReg64 .x3) (s.readReg64 .x4) i.flag.toBitVec ∧
    WriteReady t (BitVec.ofNat 64 h) (BitVec.ofNat 64 n) ∧ l.Correct i (.write h n) := by
  obtain ⟨path,next,verdict,correct⟩ := entry_contract valid entry data
  rw [choice] at next verdict correct
  exact ⟨path,next,checked_operands s l i,verdict,correct⟩

end Discv5.PacketEncode.ARM64
