import Proofs.Discv5SetEndpointARM64
import Proofs.Discv5StoreBEEthLib
import Models.Discv5SetEndpointARM64Boundary

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline

theorem literal_targets (base : Address) :
    sitePC base 14 + (-3556#64) = (literalRegion base literalBindings[0]!).base ∧
    sitePC base 20 + (-3576#64) = (literalRegion base literalBindings[1]!).base ∧
    sitePC base 26 + (-3596#64) = (literalRegion base literalBindings[2]!).base ∧
    sitePC base 32 + (-3616#64) = (literalRegion base literalBindings[3]!).base := by
  simp only [sitePC, literalRegion,BitVec.add_assoc]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Replay.append {base stop : Address} {s m t : State} {head tail : List Event}
    (first : Replay base stop s head m) (rest : Replay base stop m tail t) :
    Replay base stop s (head ++ tail) t := by
  induction first with
  | done => exact rest
  | next i live inside pc fetched _ ih => exact .next i live inside pc fetched (ih rest)
  | entrySet i permitted pc link ready native _ ih =>
    rw [List.append_assoc]
    exact .entrySet i permitted pc link ready native (ih rest)
  | storeBE pc link ready native _ ih =>
    rw [List.append_assoc]
    exact .storeBE pc link ready native (ih rest)

theorem retire {base stop : Address} {s t : State} (i : Site)
    (loaded : ImageLoaded base s.mem) (live : s.status = .Running) (inside : s.pc ≠ stop)
    (pc : s.pc = sitePC base i)
    (step : (program base).evalInst instructions[i.val]! s = t) :
    Replay base stop s [.caller (observe s instructions[i.val]!)] t := by
  rw [← step]
  exact .next i live inside pc (by rw [pc]; exact fetch_image loaded i) (.done _)

theorem complete_table_call {initial s : State} (checked : Equal Discv5.EntrySet.ARM64.requirements) {i : Site}
    (site : EntryCall i) (pc : s.pc = entrySetPC initial.pc)
    (link : Discv5.EntrySet.ARM64.continuation s = sitePC initial.pc i + 4)
    (ready : Discv5.EntrySet.ARM64.Entry s) :
    ∃ t child,
      Replay initial.pc (continuation initial) s (child.map Event.entrySet) t ∧
      Discv5.EntrySet.ARM64.Completed s t child ∧
      Discv5.EntrySet.ARM64.Result s t ∧ child.length ≤ 6500 := by
  obtain ⟨t,events,done,bound,_⟩ := checked.termination s ready
  refine ⟨t,events,?_,done,checked.reference s t events ready done,bound⟩
  have complete := Replay.entrySet (base:=initial.pc) (stop:=continuation initial) i site pc link ready done (Replay.done t)
  simpa only [List.append_nil] using complete

theorem complete_store_call {initial s : State} (checked : Equal Discv5.StoreBE.ARM64.requirements)
    (pc : s.pc = storeBEPC initial.pc)
    (link : s.readReg64 .lr = sitePC initial.pc 44)
    (ready : Discv5.StoreBE.ARM64.Entry (storeBEPC initial.pc) s) :
    ∃ t child,
      Replay initial.pc (continuation initial) s (child.map Event.storeBE) t ∧
      Discv5.StoreBE.ARM64.Call (storeBEPC initial.pc) s t
        (5 * (Discv5.StoreBE.ARM64.output s).size + 3) child ∧
      t.mem.readBytes (Discv5.StoreBE.ARM64.output s).base (Discv5.StoreBE.ARM64.output s).size =
        Discv5.StoreBE.encode (s.readReg64 .x1) (Discv5.StoreBE.ARM64.output s).size := by
  obtain ⟨⟨t,events,done,_⟩,_⟩ := checked.termination (storeBEPC initial.pc) s ready
  refine ⟨t,events,?_,done,?_⟩
  · have complete := Replay.storeBE (base:=initial.pc) (stop:=continuation initial) pc link ready done (Replay.done t)
    simpa only [List.append_nil] using complete
  · simpa only [Discv5.StoreBE.ethlibEncode_eq_encode] using
      checked.reference (storeBEPC initial.pc) s t _ events ready done

end Discv5.SetEndpoint.ARM64
