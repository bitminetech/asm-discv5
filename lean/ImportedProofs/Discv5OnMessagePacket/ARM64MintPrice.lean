import ImportedProofs.Discv5OnMessagePacket.ARM64Minted
import ImportedProofs.Discv5OnMessagePacket.MintGeometry

namespace Discv5.ChallengeNew.ARM64
open Arm64 Crypto.ARM64.Imported
open OnMessagePacket (MintGeometry)

set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

def geometry (s : State) : MintGeometry :=
  ⟨s.pc,s.sp,s.readReg64 .lr,scratch s,root s,challenge s,
    fun i => ((input s).nodes i.val).marker != 0#8,matchedSlot s⟩

theorem same_geometry {s t : State} (same : geometry s = geometry t) : PublicInputs s t :=
  ⟨congrArg MintGeometry.base same,congrArg MintGeometry.stack same,
    congrArg MintGeometry.link same,congrArg MintGeometry.scratch same,
    congrArg MintGeometry.state same,congrArg MintGeometry.slot same,
    fun j hj => congrFun (congrArg MintGeometry.occupied same) ⟨j,hj⟩,
    congrArg MintGeometry.found same⟩

def Measured (sha : Word) (calls : Random.ARM64.BranchWords) (g : MintGeometry) (n : Nat) : Prop :=
  ∃ s t trace, geometry s = g ∧ Entry s sha calls ∧
    Completed s t trace ∧ trace.length = n

/-- Charge a representative of the public layout. The callee's public
    trace theorem makes this independent of the choice of representative. -/
noncomputable def allowance (sha : Word) (calls : Random.ARM64.BranchWords) (g : MintGeometry) : Nat := by
  classical
  exact if h : ∃ n, Measured sha calls g n then Classical.choose h else 0

theorem measured_cost {sha calls s t trace}
    (entry : Entry s sha calls) (run : Completed s t trace) :
    trace.length = allowance sha calls (geometry s) := by
  classical
  have available : ∃ n, Measured sha calls (geometry s) n :=
    ⟨_,s,t,trace,rfl,entry,run,rfl⟩
  rw [allowance,dif_pos available]
  obtain ⟨u,v,ys,same,ok,path,len⟩ := Classical.choose_spec available
  have agree := ARM64.discv5_challenge_new.equal.publicTrace sha calls s u t v trace ys
    entry ok (same_geometry same.symm) run path
  have eq := congrArg (fun q => q.instructions.length) agree.1
  simp only [publicTrace,List.length_map] at eq
  exact eq.trans len

theorem Completed.unique {s t u trace ys}
    (left : Completed s t trace) (right : Completed s u ys) :
    t = u ∧ trace = ys :=
  And.symm (left.run.first_return_trace right.run left.returned right.returned left.first right.first)

end Discv5.ChallengeNew.ARM64
