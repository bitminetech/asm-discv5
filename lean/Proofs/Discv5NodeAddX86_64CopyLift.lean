import Proofs.Discv5NodeAddX86_64CopyPrepare
import Equal.Discv5CopyX86_64

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

theorem copy_fetch_instruction {base : Address} {s : Cpu} {i : Instr}
    (fetched : Discv5.Copy.X86_64.fetch base s = some i) :
    i ∈ Discv5.Copy.X86_64.instructions := by
  unfold Discv5.Copy.X86_64.fetch at fetched
  dsimp only at fetched

  split at fetched
  · unfold Discv5.Copy.X86_64.decode at fetched
    split at fetched <;> simp_all [Discv5.Copy.X86_64.instructions]
  · contradiction

private def copyDeltas : List Val :=
  Discv5.Copy.X86_64.offsets.map (fun off => BitVec.ofNat 64 off - 8544#64)

private theorem copy_outer_fetch_none (base : Val) (s : Cpu) (d : Val)
    (member : d ∈ copyDeltas) (pc : s.rip = base + d) :
    fetch base s = none ∧ Discv5.ENREndpoint.X86_64.fetch (childPC base .endpoint) s = none ∧
    Discv5.Model.ByteEqual.X86_64.fetch (childPC base .equal) s = none ∧
    Discv5.NodeFind.X86_64.fetch (childPC base .find) s = none ∧
    Discv5.IPFits.X86_64.fetch (childPC base .fits) s = none ∧
    Discv5.Bucket.X86_64.fetch (childPC base .bucket) s = none := by
  have ownAbsent : d.toNat ∉ offsets := by
    have all : (copyDeltas.all (fun d => decide (d.toNat ∉ offsets))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d member)
  have endpointAbsent : (d + 1840#64).toNat ∉ Discv5.ENREndpoint.X86_64.offsets := by
    have all : (copyDeltas.all (fun d => decide ((d + 1840#64).toNat ∉ Discv5.ENREndpoint.X86_64.offsets))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d member)
  have equalAbsent : Discv5.Model.ByteEqual.X86_64.siteAt (d + 8512#64).toNat = none := by
    have all : (copyDeltas.all (fun d => decide (Discv5.Model.ByteEqual.X86_64.siteAt (d + 8512#64).toNat = none))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d member)
  have findOutside : ¬(d + 816#64).toNat < Discv5.NodeFind.Image.x86_64.length := by
    have all : (copyDeltas.all (fun d => decide (¬(d + 816#64).toNat < Discv5.NodeFind.Image.x86_64.length))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d member)
  have fitsAbsent : (d + 320#64).toNat ∉ Discv5.IPFits.X86_64.offsets := by
    have all : (copyDeltas.all (fun d => decide ((d + 320#64).toNat ∉ Discv5.IPFits.X86_64.offsets))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d member)
  have lanAbsent : (d + 592#64).toNat ∉ Discv5.IPLAN.X86_64.offsets := by
    have all : (copyDeltas.all (fun d => decide ((d + 592#64).toNat ∉ Discv5.IPLAN.X86_64.offsets))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d member)
  have prefixAbsent : Discv5.Model.PrefixEqual.X86_64.siteAt (d + 400#64).toNat = none := by
    have all : (copyDeltas.all (fun d => decide (Discv5.Model.PrefixEqual.X86_64.siteAt (d + 400#64).toNat = none))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d member)
  have bucketOutside : ¬(d + 880#64).toNat < Discv5.Bucket.X86_64.image.length := by
    have all : (copyDeltas.all (fun d => decide (¬(d + 880#64).toNat < Discv5.Bucket.X86_64.image.length))) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d member)
  have logBeyond : Discv5.LogDistance.X86_64.byteImage.length ≤ (d + 8464#64).toNat := by
    have all : (copyDeltas.all (fun d => decide (Discv5.LogDistance.X86_64.byteImage.length ≤ (d + 8464#64).toNat))) = true := by decide +kernel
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

theorem copy_fetch_position {base : Address} {s : Cpu} {i : Instr}
    (fetched : Discv5.Copy.X86_64.fetch (childPC base .copy) s = some i) :
    ∃ off ∈ Discv5.Copy.X86_64.offsets,
      s.rip = childPC base .copy + BitVec.ofNat 64 off ∧
      (BitVec.ofNat 64 off - 8544#64) ∈ copyDeltas := by
  have off : (s.rip - childPC base .copy).toNat ∈ Discv5.Copy.X86_64.offsets := by
    unfold Discv5.Copy.X86_64.fetch at fetched
    dsimp only at fetched
    split at fetched
    · assumption
    · contradiction
  refine ⟨_, off, ?_, ?_⟩
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  · exact List.mem_map.mpr ⟨_, off, rfl⟩

theorem inline_copy {g : Grants} {initial u v : Cpu} (entry : Entry g initial enr)
    {trace : List Discv5.Copy.X86_64.Observation} {stop : Address}
    (run : Discv5.Copy.X86_64.Retires (childPC initial.rip .copy) stop u trace v) :
    ∃ events, Replay initial.rip (continuation initial) u events v ∧ events.length = trace.length := by
  induction run with
  | done => exact ⟨[], .done _, rfl⟩
  | @next current final instruction tail live inside fetched rest ih =>
    obtain ⟨off, offMember, here, member⟩ := copy_fetch_position fetched
    let d := BitVec.ofNat 64 off - 8544#64
    have pc : current.rip = initial.rip + d := by
      rw [here]
      simp only [d, childPC, childOffset, BitVec.sub_eq_add_neg]
      ac_rfl
    have region : childCode initial .copy ∈ codeRegions initial := by simp [codeRegions]
    have bound : ∀ off ∈ Discv5.Copy.X86_64.offsets, off < Discv5.Copy.Image.x86_64.length := by decide +kernel
    have pos : (childCode initial .copy).Contains current.rip := by
      rw [here]
      exact Discv5.Bucket.X86_64.offset_in (entry.codeValid _ region) (bound off offMember)
    have away : current.rip ≠ continuation initial := fun same => entry.returnOutside _ region (same ▸ pos)
    obtain ⟨caller, endpoint, equal, find, fits, bucket⟩ := copy_outer_fetch_none initial.rip current d member pc
    have absent : Discv5.Model.NodeCount.X86_64.siteAt (d + 704#64).toNat = none := by
      have all : (copyDeltas.all (fun d => decide (Discv5.Model.NodeCount.X86_64.siteAt (d + 704#64).toNat = none))) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp all d member)
    have count : Discv5.Model.NodeCount.X86_64.fetch (childPC initial.rip .count) current = none := by
      unfold Discv5.Model.NodeCount.X86_64.fetch
      rw [pc, show childPC initial.rip .count = initial.rip - 704#64 from rfl,
        show initial.rip + d - (initial.rip - 704#64) = d + 704#64 from by
          simpa using relative_difference initial.rip d 0#64 704#64, absent]
      rfl
    have zeroAbsent : (d + 8528#64).toNat ∉ Discv5.Zero.X86_64.offsets := by
      have all : (copyDeltas.all (fun d => decide ((d + 8528#64).toNat ∉ Discv5.Zero.X86_64.offsets))) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp all d member)
    have zero : Discv5.Zero.X86_64.fetch (childPC initial.rip .zero) current = none := by
      unfold Discv5.Zero.X86_64.fetch
      dsimp only
      rw [pc, show childPC initial.rip .zero = initial.rip - 8528#64 from rfl,
        show initial.rip + d - (initial.rip - 8528#64) = d + 8528#64 from by
          simpa using relative_difference initial.rip d 0#64 8528#64, if_neg zeroAbsent]
    have outer : linkedFetch initial.rip current = some instruction := by
      simp [linkedFetch, caller, endpoint, equal, find, fits, bucket, count, zero, fetched]
    obtain ⟨events, path, length⟩ := ih
    refine ⟨observe current instruction :: events, Replay.next live away outer path, ?_⟩
    simpa using congrArg Nat.succ length

def copyAccess (e : Discv5.Copy.X86_64.Observation) : Access :=
  ⟨e.fetch, e.width, e.read, e.write.map (fun a => (a,1))⟩

theorem copy_observe {base : Address} {s : Cpu} {i : Instr}
    (fetched : Discv5.Copy.X86_64.fetch base s = some i) :
    observe s i = copyAccess (Discv5.Copy.X86_64.observe s i) := by
  have member := copy_fetch_instruction fetched
  simp only [Discv5.Copy.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;>
    simp [observe, copyAccess, Discv5.Copy.X86_64.observe, Discv5.Copy.X86_64.loadCounter,
      Discv5.Copy.X86_64.copyBytes, Discv5.Copy.X86_64.setResult, Discv5.Copy.X86_64.ret] <;>
    split <;> rfl


theorem inline_copy_exact {g : Grants} {initial u v : Cpu} (entry : Entry g initial enr)
    {trace : List Discv5.Copy.X86_64.Observation} {stop : Address}
    (run : Discv5.Copy.X86_64.Retires (childPC initial.rip .copy) stop u trace v) :
    Replay initial.rip (continuation initial) u (trace.map copyAccess) v := by
  induction run with
  | done => exact .done _
  | @next current final instruction tail live inside fetched rest ih =>
    obtain ⟨off, offMember, here, member⟩ := copy_fetch_position fetched
    let d := BitVec.ofNat 64 off - 8544#64
    have pc : current.rip = initial.rip + d := by
      rw [here]
      simp only [d, childPC, childOffset, BitVec.sub_eq_add_neg]
      ac_rfl
    have region : childCode initial .copy ∈ codeRegions initial := by simp [codeRegions]
    have bound : ∀ off ∈ Discv5.Copy.X86_64.offsets, off < Discv5.Copy.Image.x86_64.length := by decide +kernel
    have pos : (childCode initial .copy).Contains current.rip := by
      rw [here]
      exact Discv5.Bucket.X86_64.offset_in (entry.codeValid _ region) (bound off offMember)
    have away : current.rip ≠ continuation initial := fun same => entry.returnOutside _ region (same ▸ pos)
    obtain ⟨caller, endpoint, equal, find, fits, bucket⟩ := copy_outer_fetch_none initial.rip current d member pc
    have absent : Discv5.Model.NodeCount.X86_64.siteAt (d + 704#64).toNat = none := by
      have all : (copyDeltas.all (fun d => decide (Discv5.Model.NodeCount.X86_64.siteAt (d + 704#64).toNat = none))) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp all d member)
    have count : Discv5.Model.NodeCount.X86_64.fetch (childPC initial.rip .count) current = none := by
      unfold Discv5.Model.NodeCount.X86_64.fetch
      rw [pc, show childPC initial.rip .count = initial.rip - 704#64 from rfl,
        show initial.rip + d - (initial.rip - 704#64) = d + 704#64 from by
          simpa using relative_difference initial.rip d 0#64 704#64, absent]
      rfl
    have zeroAbsent : (d + 8528#64).toNat ∉ Discv5.Zero.X86_64.offsets := by
      have all : (copyDeltas.all (fun d => decide ((d + 8528#64).toNat ∉ Discv5.Zero.X86_64.offsets))) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp all d member)
    have zero : Discv5.Zero.X86_64.fetch (childPC initial.rip .zero) current = none := by
      unfold Discv5.Zero.X86_64.fetch
      dsimp only
      rw [pc, show childPC initial.rip .zero = initial.rip - 8528#64 from rfl,
        show initial.rip + d - (initial.rip - 8528#64) = d + 8528#64 from by
          simpa using relative_difference initial.rip d 0#64 8528#64, if_neg zeroAbsent]
    have outer : linkedFetch initial.rip current = some instruction := by
      simp [linkedFetch, caller, endpoint, equal, find, fits, bucket, count, zero, fetched]
    simpa only [List.map_cons, ← copy_observe fetched] using Replay.next live away outer ih

end Discv5.NodeAdd.X86_64
