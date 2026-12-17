import ImportedProofs.Discv5LookupAdvance.ARM64Identity

namespace Discv5.LookupDistances.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (savedBytes saved_length)
open Discv5.PacketEncode.ARM64 (fixedRegs)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

theorem distance_fixed {s t : State} {xs : List Access} (entry : Entry s)
    (path : Completed s t xs) : fixedRegs t = fixedRegs s := by
  have callee := ARM64.discv5_log_distance.equal
  have done := execution_of_completed callee entry path
  have eq := done.ambient
  obtain ⟨child,log,sites,ran,computed,_⟩ := done.decomposition
  obtain ⟨childPC, childSP, childRunning, childFrame⟩ := callee.abi _ _ _ (callee_entry entry) ran
  have childMem := (callee.memorySafety _ _ _ (callee_entry entry) ran).2
  have spillMem := childMem.trans (entered_mem s)
  have loaded : ImageLoaded s.pc child.mem := by
    rw [spillMem]
    exact caller_image_spill (s := s) entry (bytes := savedBytes s 6) (by rw [saved_length])
  have childValue := callee.reference _ _ _ (callee_entry entry) ran
  obtain ⟨left, right⟩ := entered_ids entry
  rw [left, right] at childValue
  have value : child.readReg64 .x0 = BitVec.ofNat 64 (distance s) := childValue
  obtain ⟨⟨small,route⟩,run,_⟩ := Option.map_eq_some_iff.mp computed
  obtain ⟨large,math,agreement,last,frame,_⟩ :=
    scalar_replay entry run loaded childRunning (scalar_start_match childPC value)
  have finish : BeforeRestore s large :=
    ⟨agreement.1.trans (congrArg _ last),frame.2.1.trans childSP,
      (congrArg State.status frame.2.2.1).trans childRunning,frame.1.trans spillMem⟩
  have start := ((setup entry).append (invoke entry)).append (callee_replay callee entry ran)
  have replay := (start.append math).append ((restore_five entry finish).append (restore_return entry finish))
  have terminal : (returned s large).pc = continuation s := rfl
  have final := (path.1.unique replay path.2 terminal).1
  have reserved : t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := by
    rw [final]
    have mathReg := frame.2.2.2 18 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have logged := childFrame.registers 18 (by decide) (by decide) (by decide) (by decide) (by decide)
    exact mathReg.trans logged
  have vec := congrArg State.vregs eq
  have flags := congrArg State.fpsr eq
  have thread := congrArg State.tpidrEl0 eq
  exact Prod.ext vec (Prod.ext flags (Prod.ext thread reserved))

end Discv5.LookupDistances.ARM64
