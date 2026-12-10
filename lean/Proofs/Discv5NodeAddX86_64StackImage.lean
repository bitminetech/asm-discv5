import Proofs.Discv5NodeAddX86_64StackGraph

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

private def codeBytes (mem : Mem) (start : Val) (size : Nat) : List UInt8 :=
  (List.range size).map fun i => UInt8.ofBitVec (mem.read (start + BitVec.ofNat 64 i))

private theorem code_byte_stable {g : Grants} {s u : Cpu} {trace : List Access}
    (entry : Entry g s enr) (run : Replay s.rip (continuation s) s trace u)
    {code : Region} (member : code ∈ codeRegions s) {address : Val} (inside : code.Contains address) :
    u.mem.read address = s.mem.read address := by
  apply native_prefix_write_frame entry run
  intro region listed hit
  simp only [writeRegions, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | table | refresh
  · have width : code.size ≠ 192 := by
      have contains : code.size ∈ (codeRegions s).map Region.size := List.mem_map.mpr ⟨code, member, rfl⟩
      intro same
      rw [same] at contains
      have static : 192 ∉ [Image.x86_64.length,Discv5.LogDistance.X86_64.byteImage.length,
          Discv5.IPLAN.Image.x86_64.length,Discv5.Model.PrefixEqual.Image.x86_64Bytes.length,
          childExtent .endpoint,childExtent .equal,childExtent .find,childExtent .fits,
          childExtent .bucket,childExtent .count,childExtent .zero,childExtent .copy] := by decide +kernel
      exact static contains
    have apart : code ≠ stack s := fun eq => width (congrArg Region.size eq)
    exact entry.stackSeparate _ (List.mem_append_right _ member) apart address hit inside
  · subst region
    exact entry.portableSeparate _ (by simp) code (List.mem_append_right _ member) address hit inside
  · subst region
    exact entry.portableSeparate _ (by simp) code (List.mem_append_right _ member) address hit inside

private theorem code_bytes_stable {g : Grants} {s u : Cpu} {trace : List Access}
    (entry : Entry g s enr) (run : Replay s.rip (continuation s) s trace u)
    {code : Region} (member : code ∈ codeRegions s) {offset width : Nat} (fit : offset+width ≤ code.size) :
    codeBytes u.mem (code.base + BitVec.ofNat 64 offset) width =
      codeBytes s.mem (code.base + BitVec.ofNat 64 offset) width := by
  unfold codeBytes
  apply List.map_congr_left
  intro i listed
  congr 1
  apply code_byte_stable entry run member
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have bound := List.mem_range.mp listed
  exact Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (by omega)

private theorem full_code_stable {g : Grants} {s u : Cpu} {trace : List Access}
    (entry : Entry g s enr) (run : Replay s.rip (continuation s) s trace u)
    {code : Region} (member : code ∈ codeRegions s) :
    codeBytes u.mem code.base code.size = codeBytes s.mem code.base code.size := by
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
    code_bytes_stable entry run member (offset := 0) (width := code.size) (by omega)

/-- Fetch from the immutable slices checked by the entry and replay frame. -/
private def frozenDecode (offset : Nat) (offsets : List Nat)
    (bytes : List UInt8) (decode : List UInt8 → Option Instr) : Option Instr :=
  if offset ∈ offsets then decode (bytes.drop offset) else none

def frozenFetch (relative : Val) : Option Instr :=
  let d (below : Val) := (relative + below).toNat
  let equal := Discv5.Model.ByteEqual.X86_64.siteAt (d 8512) |>.bind fun site =>
    Discv5.Model.ByteEqual.X86_64.decode (Discv5.Model.ByteEqual.X86_64.siteBytes site)
  let find := if d 816 < Discv5.NodeFind.Image.x86_64.length then
    frozenDecode (d 816) Discv5.NodeFind.X86_64.offsets Discv5.NodeFind.Image.x86_64 Discv5.NodeFind.X86_64.decode
    else equal
  let prefixEqual := Discv5.Model.PrefixEqual.X86_64.siteAt (d (320 + 80#64)) |>.bind fun site =>
    Discv5.Model.PrefixEqual.X86_64.decode (Discv5.Model.PrefixEqual.X86_64.siteBytes site)
  let fits := (frozenDecode (d 320) Discv5.IPFits.X86_64.offsets Discv5.IPFits.Image.x86_64 Discv5.IPFits.X86_64.decode).orElse
    fun _ => (frozenDecode (d (320 + 272#64)) Discv5.IPLAN.X86_64.offsets Discv5.IPLAN.Image.x86_64 Discv5.IPLAN.X86_64.decode).orElse
      fun _ => prefixEqual
  let bucket := if d 880 < Discv5.Bucket.X86_64.image.length then
    frozenDecode (d 880) Discv5.Bucket.X86_64.offsets Discv5.Bucket.X86_64.image Discv5.Bucket.X86_64.decode
    else Discv5.LogDistance.X86_64.decode (Discv5.LogDistance.X86_64.byteImage.drop (d (880 + 7584#64)))
  let count := Discv5.Model.NodeCount.X86_64.siteAt (d 704) |>.bind fun site =>
    Discv5.Model.NodeCount.X86_64.decode (Discv5.Model.NodeCount.X86_64.siteBytes site)
  (frozenDecode relative.toNat offsets Image.x86_64 decode).orElse fun _ =>
  (frozenDecode (d 1840) Discv5.ENREndpoint.X86_64.offsets Discv5.ENREndpoint.Image.x86_64 Discv5.ENREndpoint.X86_64.decode).orElse fun _ =>
  equal.orElse fun _ => find.orElse fun _ => fits.orElse fun _ => bucket.orElse fun _ => count.orElse fun _ =>
  (frozenDecode (d 8528) Discv5.Zero.X86_64.offsets Discv5.Zero.X86_64.image Discv5.Zero.X86_64.decode).orElse fun _ =>
  frozenDecode (d 8544) Discv5.Copy.X86_64.offsets Discv5.Copy.Image.x86_64 Discv5.Copy.X86_64.decode

theorem stack_graph_decoding (site : FrameSite) (member : site ∈ stackSites) :
    frozenFetch site.pc.offset = some site.instruction := by
  have check : stackSites.all (fun v => decide (frozenFetch v.pc.offset = some v.instruction)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check site member)

private theorem selected_pc {k : Nat} {offsets : List Nat} {off : Nat} {site : Fin k}
    (found : ((List.finRange k).find? (fun index => offsets[index.val]! == off)) = some site) :
    offsets[site.val]! = off := by
  simpa only [beq_iff_eq] using List.find?_some found

private theorem code_pc_add (address base : Val) :
    base + BitVec.ofNat 64 (address-base).toNat = address := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

private theorem frozen_equal {g : Grants} {s u : Cpu} {trace : List Access}
    (entry : Entry g s enr) (run : Replay s.rip (continuation s) s trace u) :
    Discv5.Model.ByteEqual.X86_64.fetch (childCode s .equal).base u =
      (Discv5.Model.ByteEqual.X86_64.siteAt (u.rip - (childCode s .equal).base).toNat |>.bind fun site =>
        Discv5.Model.ByteEqual.X86_64.decode (Discv5.Model.ByteEqual.X86_64.siteBytes site)) := by
  unfold Discv5.Model.ByteEqual.X86_64.fetch
  cases found : Discv5.Model.ByteEqual.X86_64.siteAt (u.rip - (childCode s .equal).base).toNat with
  | none => rfl
  | some site =>
    have relative := selected_pc found
    have pc : u.rip = Discv5.Model.ByteEqual.X86_64.sitePC (childCode s .equal).base site := by
      unfold Discv5.Model.ByteEqual.X86_64.sitePC
      rw [relative, code_pc_add]
    have registered : childCode s .equal ∈ codeRegions s := by simp [codeRegions]
    have bounds : ∀ j : Fin 14, Discv5.Model.ByteEqual.X86_64.offsets[j.val]! +
        (Discv5.Model.ByteEqual.X86_64.instructions[j.val]!).len ≤ (childCode s .equal).size := show ∀ j, _ ≤ Discv5.Model.ByteEqual.Image.x86_64Bytes.length from by decide +kernel
    have bytes := code_bytes_stable entry run registered (bounds site)
    change Discv5.Model.ByteEqual.X86_64.decode (Discv5.Model.ByteEqual.X86_64.codeBytes u.mem u.rip
      (Discv5.Model.ByteEqual.X86_64.instructions[site.val]!).len) = _
    rw [pc]
    rw [show Discv5.Model.ByteEqual.X86_64.codeBytes u.mem
          (Discv5.Model.ByteEqual.X86_64.sitePC (childCode s .equal).base site)
          (Discv5.Model.ByteEqual.X86_64.instructions[site.val]!).len =
        Discv5.Model.ByteEqual.X86_64.codeBytes s.mem
          (Discv5.Model.ByteEqual.X86_64.sitePC (childCode s .equal).base site)
          (Discv5.Model.ByteEqual.X86_64.instructions[site.val]!).len from bytes]
    have loaded : Discv5.Model.ByteEqual.X86_64.codeBytes s.mem (Discv5.Model.ByteEqual.X86_64.sitePC (childCode s .equal).base site)
          (Discv5.Model.ByteEqual.X86_64.instructions[site.val]!).len = Discv5.Model.ByteEqual.X86_64.siteBytes site := entry.equalImage site
    rw [loaded]
    rfl

private theorem frozen_prefix {g : Grants} {s u : Cpu} {trace : List Access}
    (entry : Entry g s enr) (run : Replay s.rip (continuation s) s trace u) :
    Discv5.Model.PrefixEqual.X86_64.fetch (prefixCode s).base u =
      (Discv5.Model.PrefixEqual.X86_64.siteAt (u.rip - (prefixCode s).base).toNat |>.bind fun site =>
        Discv5.Model.PrefixEqual.X86_64.decode (Discv5.Model.PrefixEqual.X86_64.siteBytes site)) := by
  unfold Discv5.Model.PrefixEqual.X86_64.fetch
  cases found : Discv5.Model.PrefixEqual.X86_64.siteAt (u.rip - (prefixCode s).base).toNat with
  | none => rfl
  | some site =>
    have relative := selected_pc found
    have pc : u.rip = Discv5.Model.PrefixEqual.X86_64.sitePC (prefixCode s).base site := by
      unfold Discv5.Model.PrefixEqual.X86_64.sitePC
      rw [relative, code_pc_add]
    have registered : prefixCode s ∈ codeRegions s := by simp [codeRegions]
    have bounds : ∀ j : Fin 24, Discv5.Model.PrefixEqual.X86_64.offsets[j.val]! +
        (Discv5.Model.PrefixEqual.X86_64.instructions[j.val]!).len ≤ (prefixCode s).size := show ∀ j, _ ≤ Discv5.Model.PrefixEqual.Image.x86_64Bytes.length from by decide +kernel
    have bytes := code_bytes_stable entry run registered (bounds site)
    change Discv5.Model.PrefixEqual.X86_64.decode (Discv5.Model.PrefixEqual.X86_64.codeBytes u.mem u.rip
      (Discv5.Model.PrefixEqual.X86_64.instructions[site.val]!).len) = _
    rw [pc]
    rw [show Discv5.Model.PrefixEqual.X86_64.codeBytes u.mem
          (Discv5.Model.PrefixEqual.X86_64.sitePC (prefixCode s).base site)
          (Discv5.Model.PrefixEqual.X86_64.instructions[site.val]!).len =
        Discv5.Model.PrefixEqual.X86_64.codeBytes s.mem
          (Discv5.Model.PrefixEqual.X86_64.sitePC (prefixCode s).base site)
          (Discv5.Model.PrefixEqual.X86_64.instructions[site.val]!).len from bytes]
    have loaded : Discv5.Model.PrefixEqual.X86_64.codeBytes s.mem (Discv5.Model.PrefixEqual.X86_64.sitePC (prefixCode s).base site)
          (Discv5.Model.PrefixEqual.X86_64.instructions[site.val]!).len = Discv5.Model.PrefixEqual.X86_64.siteBytes site := entry.prefixImage site
    rw [loaded]
    rfl

private theorem frozen_count {g : Grants} {s u : Cpu} {trace : List Access}
    (entry : Entry g s enr) (run : Replay s.rip (continuation s) s trace u) :
    Discv5.Model.NodeCount.X86_64.fetch (childCode s .count).base u =
      (Discv5.Model.NodeCount.X86_64.siteAt (u.rip - (childCode s .count).base).toNat |>.bind fun site =>
        Discv5.Model.NodeCount.X86_64.decode (Discv5.Model.NodeCount.X86_64.siteBytes site)) := by
  unfold Discv5.Model.NodeCount.X86_64.fetch
  cases found : Discv5.Model.NodeCount.X86_64.siteAt (u.rip - (childCode s .count).base).toNat with
  | none => rfl
  | some site =>
    have relative := selected_pc found
    have pc : u.rip = Discv5.Model.NodeCount.X86_64.sitePC (childCode s .count).base site := by
      unfold Discv5.Model.NodeCount.X86_64.sitePC
      rw [relative, code_pc_add]
    have registered : childCode s .count ∈ codeRegions s := by simp [codeRegions]
    have bounds : ∀ j : Fin 31, Discv5.Model.NodeCount.X86_64.offsets[j.val]! +
        (Discv5.Model.NodeCount.X86_64.instructionAt j).len ≤ (childCode s .count).size := show ∀ j, _ ≤ Discv5.Model.NodeCount.Image.x86_64Bytes.length from by decide +kernel
    have bytes := code_bytes_stable entry run registered (bounds site)
    change Discv5.Model.NodeCount.X86_64.decode (Discv5.Model.NodeCount.X86_64.codeBytes u.mem u.rip
      (Discv5.Model.NodeCount.X86_64.instructionAt site).len) = _
    rw [pc]
    rw [show Discv5.Model.NodeCount.X86_64.codeBytes u.mem
          (Discv5.Model.NodeCount.X86_64.sitePC (childCode s .count).base site)
          (Discv5.Model.NodeCount.X86_64.instructionAt site).len =
        Discv5.Model.NodeCount.X86_64.codeBytes s.mem
          (Discv5.Model.NodeCount.X86_64.sitePC (childCode s .count).base site)
          (Discv5.Model.NodeCount.X86_64.instructionAt site).len from bytes]
    have loaded : Discv5.Model.NodeCount.X86_64.codeBytes s.mem (Discv5.Model.NodeCount.X86_64.sitePC (childCode s .count).base site)
          (Discv5.Model.NodeCount.X86_64.instructionAt site).len = Discv5.Model.NodeCount.X86_64.siteBytes site := entry.countImage site
    rw [loaded]
    rfl

theorem linked_fetch_frozen {g : Grants} {s u : Cpu} {trace : List Access}
    (entry : Entry g s enr) (run : Replay s.rip (continuation s) s trace u) :
    linkedFetch s.rip u = frozenFetch (u.rip-s.rip) := by
  have rootCode : ImageLoaded (callerCode s).base u.mem :=
    (full_code_stable entry run (code := callerCode s) (by simp [codeRegions])).trans entry.ownImage
  have endpointCode : Discv5.ENREndpoint.X86_64.ImageLoaded (childCode s .endpoint).base u.mem :=
    (full_code_stable entry run (code := childCode s .endpoint) (by simp [codeRegions])).trans entry.endpointImage
  have findCode : Discv5.NodeFind.X86_64.ImageLoaded (childCode s .find).base u.mem :=
    (full_code_stable entry run (code := childCode s .find) (by simp [codeRegions])).trans entry.findImage
  have fitsCode : Discv5.IPFits.X86_64.ImageLoaded (childCode s .fits).base u.mem :=
    (full_code_stable entry run (code := childCode s .fits) (by simp [codeRegions])).trans entry.fitsImage
  have bucketCode : Discv5.Bucket.X86_64.ImageLoaded (childCode s .bucket).base u.mem :=
    (full_code_stable entry run (code := childCode s .bucket) (by simp [codeRegions])).trans entry.bucketImage
  have distanceCode : Discv5.LogDistance.X86_64.ImageLoaded (logCode s).base u.mem :=
    (full_code_stable entry run (code := logCode s) (by simp [codeRegions])).trans entry.logImage
  have lanLoaded : Discv5.IPLAN.X86_64.ImageLoaded (lanCode s).base u.mem :=
    (full_code_stable entry run (code := lanCode s) (by simp [codeRegions])).trans entry.lanImage
  have zeroCode : Discv5.Zero.X86_64.ImageLoaded (childCode s .zero).base u.mem :=
    (full_code_stable entry run (code := childCode s .zero) (by simp [codeRegions])).trans entry.zeroImage
  have copyCode : Discv5.Copy.X86_64.ImageLoaded (childCode s .copy).base u.mem :=
    (full_code_stable entry run (code := childCode s .copy) (by simp [codeRegions])).trans entry.copyImage
  have equal := frozen_equal entry run
  have pref := frozen_prefix entry run
  have count := frozen_count entry run
  simp only [linkedFetch, frozenFetch, frozenDecode]
  unfold fetch Discv5.ENREndpoint.X86_64.fetch Discv5.NodeFind.X86_64.fetch
    Discv5.IPFits.X86_64.fetch Discv5.IPFits.X86_64.fetchCaller Discv5.IPLAN.X86_64.fetch
    Discv5.Bucket.X86_64.fetch Discv5.LogDistance.X86_64.fetch Discv5.Zero.X86_64.fetch Discv5.Copy.X86_64.fetch
  have displacement (below : Val) : u.rip - (s.rip-below) = (u.rip-s.rip)+below := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.add_assoc]
  change memoryImage (callerCode s).base u.mem = Image.x86_64 at rootCode
  change Discv5.ENREndpoint.X86_64.memoryImage (childPC s.rip .endpoint) u.mem = Discv5.ENREndpoint.Image.x86_64 at endpointCode
  change Discv5.NodeFind.X86_64.memoryImage (childPC s.rip .find) u.mem = Discv5.NodeFind.Image.x86_64 at findCode
  change Discv5.IPFits.X86_64.codeBytes u.mem (childPC s.rip .fits) Discv5.IPFits.Image.x86_64.length = Discv5.IPFits.Image.x86_64 at fitsCode
  change Discv5.Bucket.X86_64.memoryImage (childPC s.rip .bucket) u.mem = Discv5.Bucket.X86_64.image at bucketCode
  change Discv5.LogDistance.X86_64.memoryImage (logCode s).base u.mem = Discv5.LogDistance.X86_64.byteImage at distanceCode
  change Discv5.IPLAN.X86_64.memoryImage (lanCode s).base u.mem = Discv5.IPLAN.Image.x86_64 at lanLoaded
  change Discv5.Zero.X86_64.memoryImage (childPC s.rip .zero) u.mem = Discv5.Zero.X86_64.image at zeroCode
  change Discv5.Copy.X86_64.memoryImage (childPC s.rip .copy) u.mem = Discv5.Copy.Image.x86_64 at copyCode
  change Discv5.Model.ByteEqual.X86_64.fetch (childPC s.rip .equal) u = _ at equal
  change Discv5.Model.PrefixEqual.X86_64.fetch (Discv5.IPFits.X86_64.prefixTarget (childPC s.rip .fits)) u = _ at pref
  change Discv5.Model.NodeCount.X86_64.fetch (childPC s.rip .count) u = _ at count
  change memoryImage s.rip u.mem = Image.x86_64 at rootCode
  change Discv5.LogDistance.X86_64.memoryImage (Discv5.Bucket.X86_64.target (childPC s.rip .bucket)) u.mem =
    Discv5.LogDistance.X86_64.byteImage at distanceCode
  change Discv5.IPLAN.X86_64.memoryImage (Discv5.IPFits.X86_64.lanTarget (childPC s.rip .fits)) u.mem =
    Discv5.IPLAN.Image.x86_64 at lanLoaded
  rw [rootCode, endpointCode, findCode, fitsCode, bucketCode, distanceCode, lanLoaded, zeroCode, copyCode,
    equal, pref, count]
  rw [show Discv5.Model.ByteEqual.X86_64.fetch (Discv5.NodeFind.X86_64.target (childPC s.rip .find)) u =
    Discv5.Model.ByteEqual.X86_64.fetch (childPC s.rip .equal) u from congrArg
      (fun p => Discv5.Model.ByteEqual.X86_64.fetch p u) (by
        simp [childPC, childOffset, Discv5.NodeFind.X86_64.target, BitVec.sub_sub]), equal]
  simp only [childCode, prefixCode, childPC, childOffset,
    Discv5.Bucket.X86_64.target, Discv5.IPFits.X86_64.lanTarget, Discv5.IPFits.X86_64.prefixTarget,
    BitVec.sub_sub, displacement]
  all_goals rfl

end Discv5.NodeAdd.X86_64
