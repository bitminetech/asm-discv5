import ImportedProofs.Discv5OnMessagePacket.X86_64Minted
import ImportedProofs.Discv5OnMessagePacket.MintGeometry

namespace Discv5.ChallengeNew.X86_64
open X86 Crypto.Baseline Crypto.X86_64
open OnMessagePacket (MintGeometry)

set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

def geometry (s : Cpu) : MintGeometry :=
  ⟨s.rip,s.regs.rsp,continuation s,scratch s,root s,challenge s,
    fun i => ((input s).nodes i.val).marker != 0#8,matchedSlot s⟩

theorem same_geometry {s t : Cpu} (same : geometry s = geometry t) : PublicInputs s t :=
  ⟨congrArg MintGeometry.base same,congrArg MintGeometry.stack same,
    congrArg MintGeometry.link same,congrArg MintGeometry.scratch same,
    congrArg MintGeometry.state same,congrArg MintGeometry.slot same,
    fun j hj => congrFun (congrArg MintGeometry.occupied same) ⟨j,hj⟩,
    congrArg MintGeometry.found same⟩

def Measured (sha : Val) (d : UInt32) (g : MintGeometry) (n : Nat) : Prop :=
  ∃ auth s t trace, geometry s = g ∧ Entry s sha d auth ∧
    Completed s sha d t trace ∧ trace.length = n

/-- Charge a representative of the public layout. The callee's public
    trace theorem makes this independent of the choice of representative. -/
noncomputable def allowance (sha : Val) (d : UInt32) (g : MintGeometry) : Nat := by
  classical
  exact if h : ∃ n, Measured sha d g n then Classical.choose h else 0

theorem measured_cost {sha d auth s t trace}
    (entry : Entry s sha d auth) (run : Completed s sha d t trace) :
    trace.length = allowance sha d (geometry s) := by
  classical
  have available : ∃ n, Measured sha d (geometry s) n :=
    ⟨_,auth,s,t,trace,rfl,entry,run,rfl⟩
  rw [allowance,dif_pos available]
  obtain ⟨other,u,v,ys,same,ok,path,len⟩ := Classical.choose_spec available
  have agree := X86_64.discv5_challenge_new.equal.publicTrace sha d auth other s u t v trace ys
    entry ok (same_geometry same.symm) run path
  exact (congrArg List.length agree.1).trans len

theorem Completed.unique {sha d auth s t u trace ys}
    (entry : Entry s sha d auth) (left : Completed s sha d t trace) (right : Completed s sha d u ys) :
    t = u ∧ trace = ys :=
  And.symm (left.run.return_unique entry right.run left.returned right.returned)

end Discv5.ChallengeNew.X86_64
