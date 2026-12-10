import Proofs.Discv5NodeAddX86_64CountRun

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def countDeltas : List Val :=
  (List.finRange 31).map (fun site => BitVec.ofNat 64 Discv5.Model.NodeCount.X86_64.offsets[site.val]! - 704#64)

theorem count_outer_fetch_none (base : Val) (s : Cpu) (d : Val)
    (member : d ∈ countDeltas) (pc : s.rip = base + d) :
    fetch base s = none ∧ Discv5.ENREndpoint.X86_64.fetch (childPC base .endpoint) s = none ∧
    Discv5.Model.ByteEqual.X86_64.fetch (childPC base .equal) s = none ∧
    Discv5.NodeFind.X86_64.fetch (childPC base .find) s = none ∧
    Discv5.IPFits.X86_64.fetch (childPC base .fits) s = none ∧
    Discv5.Bucket.X86_64.fetch (childPC base .bucket) s = none := by
  have ownAbsent : d.toNat ∉ offsets := by
    have all : (countDeltas.all (fun d => decide (d.toNat ∉ offsets))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d member)
  have endpointAbsent : (d + 1840#64).toNat ∉ Discv5.ENREndpoint.X86_64.offsets := by
    have all : (countDeltas.all (fun d => decide ((d + 1840#64).toNat ∉ Discv5.ENREndpoint.X86_64.offsets))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d member)
  have equalAbsent : Discv5.Model.ByteEqual.X86_64.siteAt (d + 8512#64).toNat = none := by
    have all : (countDeltas.all (fun d => decide (Discv5.Model.ByteEqual.X86_64.siteAt (d + 8512#64).toNat = none))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d member)
  have findOutside : ¬(d + 816#64).toNat < Discv5.NodeFind.Image.x86_64.length := by
    have all : (countDeltas.all (fun d => decide (¬(d + 816#64).toNat < Discv5.NodeFind.Image.x86_64.length))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d member)
  have fitsAbsent : (d + 320#64).toNat ∉ Discv5.IPFits.X86_64.offsets := by
    have all : (countDeltas.all (fun d => decide ((d + 320#64).toNat ∉ Discv5.IPFits.X86_64.offsets))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d member)
  have lanAbsent : (d + 592#64).toNat ∉ Discv5.IPLAN.X86_64.offsets := by
    have all : (countDeltas.all (fun d => decide ((d + 592#64).toNat ∉ Discv5.IPLAN.X86_64.offsets))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d member)
  have prefixAbsent : Discv5.Model.PrefixEqual.X86_64.siteAt (d + 400#64).toNat = none := by
    have all : (countDeltas.all (fun d => decide (Discv5.Model.PrefixEqual.X86_64.siteAt (d + 400#64).toNat = none))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d member)
  have bucketOutside : ¬(d + 880#64).toNat < Discv5.Bucket.X86_64.image.length := by
    have all : (countDeltas.all (fun d => decide (¬(d + 880#64).toNat < Discv5.Bucket.X86_64.image.length))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d member)
  have logBeyond : Discv5.LogDistance.X86_64.byteImage.length ≤ (d + 8464#64).toNat := by
    have all : (countDeltas.all (fun d => decide (Discv5.LogDistance.X86_64.byteImage.length ≤ (d + 8464#64).toNat))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d member)
  have delta (k : Val) : base + d - (base - k) = d + k := by
    simpa using relative_difference base d 0#64 k
  constructor
  · unfold fetch
    rw [pc, BitVec.add_comm base d, BitVec.add_sub_cancel, if_neg ownAbsent]
  constructor
  · unfold Discv5.ENREndpoint.X86_64.fetch
    rw [pc, show childPC base .endpoint = base - 1840#64 from rfl, delta, if_neg endpointAbsent]
  constructor
  · unfold Discv5.Model.ByteEqual.X86_64.fetch
    rw [pc, show childPC base .equal = base - 8512#64 from rfl, delta, equalAbsent]
    rfl
  constructor
  · unfold Discv5.NodeFind.X86_64.fetch
    rw [pc, show childPC base .find = base - 816#64 from rfl, delta, if_neg findOutside]
    have target : Discv5.NodeFind.X86_64.target (base - 816#64) = base - 8512#64 := by
      simp [Discv5.NodeFind.X86_64.target, BitVec.sub_sub]
    rw [target]
    unfold Discv5.Model.ByteEqual.X86_64.fetch
    rw [pc, delta, equalAbsent]
    rfl
  constructor
  · unfold Discv5.IPFits.X86_64.fetch Discv5.IPFits.X86_64.fetchCaller
      Discv5.IPLAN.X86_64.fetch Discv5.Model.PrefixEqual.X86_64.fetch
    rw [pc]
    simp only [childPC, childOffset, Discv5.IPFits.X86_64.lanTarget,
      Discv5.IPFits.X86_64.prefixTarget, BitVec.sub_sub, delta,
      show (320#64 + 272#64) = 592#64 from rfl,
      show (320#64 + 80#64) = 400#64 from rfl]
    simp only [show (320 : Val) = 320#64 from rfl,
      show ((320 : Val) + 272#64) = 592#64 from rfl,
      show ((320 : Val) + 80#64) = 400#64 from rfl,
      fitsAbsent, if_false, Option.orElse_none]
    rw [show (320#64 + 272#64) = 592#64 from rfl,
      show (320#64 + 80#64) = 400#64 from rfl]
    simp only [lanAbsent, prefixAbsent, if_false, Option.orElse_none]
    rfl
  · unfold Discv5.Bucket.X86_64.fetch
    rw [pc, show childPC base .bucket = base - 880#64 from rfl, delta, if_neg bucketOutside]
    have target : Discv5.Bucket.X86_64.target (base - 880#64) = base - 8464#64 := by
      simp [Discv5.Bucket.X86_64.target, BitVec.sub_sub]
    rw [target]
    unfold Discv5.LogDistance.X86_64.fetch
    rw [pc, delta]
    have gone : ((Discv5.LogDistance.X86_64.memoryImage (base - 8464#64) s.mem).drop (d + 8464#64).toNat) = [] := by
      apply List.drop_eq_nil_of_le
      simpa [Discv5.LogDistance.X86_64.memoryImage] using logBeyond
    rw [gone]
    rfl

theorem inline_count {g : Grants} {initial u v : Cpu} (entry : Entry g initial enr)
    {trace : List Discv5.Model.NodeCount.X86_64.Observation}
    (run : Discv5.Model.NodeCount.X86_64.Replay (childPC initial.rip .count) u trace v) :
    ∃ events, Replay initial.rip (continuation initial) u events v ∧ events.length = trace.length := by
  induction run with
  | done => exact ⟨[], .done _, rfl⟩
  | @next current final tail site here live fetched rest ih =>
    let d := BitVec.ofNat 64 Discv5.Model.NodeCount.X86_64.offsets[site.val]! - 704#64
    have member : d ∈ countDeltas := List.mem_map.mpr ⟨site, List.mem_finRange site, rfl⟩
    have pc : current.rip = initial.rip + d := by
      rw [here]
      simp [d, Discv5.Model.NodeCount.X86_64.sitePC, childPC, childOffset,
        BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm]
    have region : childCode initial .count ∈ codeRegions initial := by simp [codeRegions]
    have bounds : ∀ i : Fin 31, Discv5.Model.NodeCount.X86_64.offsets[i.val]! <
        Discv5.Model.NodeCount.Image.x86_64Bytes.length := by decide +kernel
    have pos : (childCode initial .count).Contains current.rip := by
      rw [here]
      unfold Discv5.Model.NodeCount.X86_64.sitePC
      exact Discv5.Bucket.X86_64.offset_in (entry.codeValid _ region) (bounds site)
    have away : current.rip ≠ continuation initial := fun same => entry.returnOutside _ region (same ▸ pos)
    obtain ⟨caller, endpoint, equal, find, fits, bucket⟩ := count_outer_fetch_none initial.rip current d member pc
    have outer : linkedFetch initial.rip current = some (Discv5.Model.NodeCount.X86_64.instructionAt site) := by
      simp [linkedFetch, caller, endpoint, equal, find, fits, bucket, fetched]
    obtain ⟨events, path, length⟩ := ih
    refine ⟨observe current (Discv5.Model.NodeCount.X86_64.instructionAt site) :: events,
      Replay.next live away outer path, ?_⟩
    simpa using congrArg Nat.succ length

end Discv5.NodeAdd.X86_64
