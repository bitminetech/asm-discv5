import Proofs.Discv5CandidateInsertARM64MoveGrants

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.Copy.ARM64 (writeBytes_allPerm)
open Discv5.Model.NodeCount.ARM64 (write_other)

theorem local_check_grants {initial s : State} (checked : Discv5.Requirements.ByteEqual.ARM64.Expected)
    (entry : Entry initial) (ready : Prepared initial s) : GrantedTrace initial (localCheckEvents initial) := by
  let entered := callState initial s
  have left : entered.regs.read 0#5 = localId initial :=
    (write_other s 30 0 _ _ (by decide)).trans ready.left
  have right : entered.regs.read 1#5 = node initial :=
    (write_other s 30 1 _ _ (by decide)).trans ready.right
  have width : entered.regs.read 2#5 = 32#64 :=
    (write_other s 30 2 _ _ (by decide)).trans ready.width
  have mem : entered.mem = spilled initial := ready.memory
  have call := compare_entry entry ready
  obtain ⟨native, _, returned, _⟩ := Discv5.Model.ByteEqual.ARM64.replay entered call.loaded call.running
    call.leftReadable call.rightReadable
  have done : Discv5.Requirements.ByteEqual.ARM64.Completed entered _ _ := ⟨native, returned⟩
  have safety := (checked.memorySafety entered call).2 _ _ done
  apply GrantedTrace.cons (grant_event entry 14)
  intro e present
  obtain ⟨observation, listed, rfl⟩ := List.mem_map.mp present
  have inCall : observation ∈ Discv5.Model.ByteEqual.ARM64.callTrace entered.pc
      (entered.regs.read 0#5) (entered.regs.read 1#5) (entered.regs.read 2#5).toNat := by
    rw [left, right, width]
    exact listed
  obtain ⟨executable, codeAt⟩ := safety.2.2 observation inCall
  have exec : initial.mem.canExec observation.1 4 = true := by
    rw [mem] at executable
    unfold spilled Memory.canExec at executable
    rwa [writeBytes_allPerm] at executable
  refine ⟨exec, ?_, ?_, fun _ _ impossible => by contradiction⟩
  · intro i hi
    refine ⟨findEqualCode initial.pc, by simp [findEqualCode, code], ?_⟩
    exact codeAt i hi
  · intro address access reading
    cases seen : observation.2 with
    | none => simp [mapEqual, seen] at reading
    | some p =>
      have value : some (p, 1) = some (address, access) := by simpa [mapEqual, seen] using reading
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj value)
      have used := List.mem_filterMap.mpr ⟨observation, listed, seen⟩
      obtain ⟨i, width, atInput⟩ := (Discv5.Model.ByteEqual.ARM64.callTrace_read_footprint (equalAddress initial.pc)
        (localId initial) (node initial) p 32).mp used
      rcases atInput with rfl | rfl
      · refine ⟨read_subspan entry.localRead (by omega), ?_⟩
        intro j jWidth
        have zero : j = 0 := by omega
        subst j
        have byte : (localLoan initial).Contains (localId initial + BitVec.ofNat 64 i) :=
          offset_in (local_id_valid entry) width
        exact Or.inl (Or.inr (Or.inl (by simpa using byte)))
      · refine ⟨read_subspan entry.nodeRead (by omega), ?_⟩
        intro j jWidth
        have zero : j = 0 := by omega
        subst j
        have byte : (nodeLoan initial).Contains (node initial + BitVec.ofNat 64 i) :=
          offset_in entry.nodeValid (by change i < 104; omega)
        exact Or.inl (Or.inr (Or.inr (by simpa using byte)))

end Discv5.CandidateInsert.ARM64
