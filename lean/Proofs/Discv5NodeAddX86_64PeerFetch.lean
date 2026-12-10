import Proofs.Discv5NodeAddX86_64PlatformReplay

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline

private def imageBytes (m : Mem) (base : Val) (width : Nat) : List UInt8 :=
  (List.range width).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))

private theorem patch_keeps_bytes {s t : Cpu} {a : Val} {byte : BitVec 8}
    (patch : BytePatch s t a byte) {base : Val} {width : Nat}
    (away : ∀ j < width, base + BitVec.ofNat 64 j ≠ a) :
    imageBytes t.mem base width = imageBytes s.mem base width := by
  unfold imageBytes
  apply List.map_congr_left
  intro i inside
  rw [patch.2, Mem.read_write_ne _ _ _ _ (away i (List.mem_range.mp inside))]

private theorem patch_keeps_site_bytes {s t : Cpu} {a : Val} {byte : BitVec 8}
    (patch : BytePatch s t a byte) {base : Val} {width extent : Nat}
    (fits : (s.rip - base).toNat + width ≤ extent)
    (away : ∀ j < extent, base + BitVec.ofNat 64 j ≠ a) :
    imageBytes t.mem s.rip width = imageBytes s.mem s.rip width := by
  apply patch_keeps_bytes patch
  intro j fit
  have offset : base + BitVec.ofNat 64 (s.rip - base).toNat = s.rip := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  simpa only [BitVec.ofNat_add, ← BitVec.add_assoc, offset] using
    away ((s.rip - base).toNat + j) (by omega)

private theorem peer_code_away {g : Grants} {initial : Cpu} (entry : Entry g initial enr)
    {a : Val} (outside : PeerOutside initial a) {r : Region} (member : r ∈ codeRegions initial) :
    ∀ j < r.size, r.base + BitVec.ofNat 64 j ≠ a := by
  intro j fit eq
  exact outside r (List.mem_append_left _ (List.mem_append_left _ member))
    (eq ▸ Discv5.Bucket.X86_64.offset_in (entry.codeValid r member) fit)

private theorem peer_caller_fetch {s t : Cpu} {a base : Val} {byte : BitVec 8}
    (patch : BytePatch s t a byte)
    (away : ∀ j < Image.x86_64.length, base + BitVec.ofNat 64 j ≠ a) :
    fetch base t = fetch base s := by
  have pc : t.rip = s.rip := by rw [patch.1]
  unfold fetch
  have bytes : memoryImage base t.mem = memoryImage base s.mem :=
    patch_keeps_bytes patch away
  rw [pc, bytes]

private theorem peer_endpoint_fetch {s t : Cpu} {a base : Val} {byte : BitVec 8}
    (patch : BytePatch s t a byte)
    (away : ∀ j < Discv5.ENREndpoint.Image.x86_64.length, base + BitVec.ofNat 64 j ≠ a) :
    Discv5.ENREndpoint.X86_64.fetch base t = Discv5.ENREndpoint.X86_64.fetch base s := by
  have pc : t.rip = s.rip := by rw [patch.1]
  unfold Discv5.ENREndpoint.X86_64.fetch
  have bytes : Discv5.ENREndpoint.X86_64.memoryImage base t.mem = Discv5.ENREndpoint.X86_64.memoryImage base s.mem :=
    patch_keeps_bytes patch away
  rw [pc, bytes]

private theorem peer_equal_fetch {s t : Cpu} {a base : Val} {byte : BitVec 8}
    (patch : BytePatch s t a byte)
    (away : ∀ j < Discv5.Model.ByteEqual.Image.x86_64Bytes.length, base + BitVec.ofNat 64 j ≠ a) :
    Discv5.Model.ByteEqual.X86_64.fetch base t = Discv5.Model.ByteEqual.X86_64.fetch base s := by
  have pc : t.rip = s.rip := by rw [patch.1]
  unfold Discv5.Model.ByteEqual.X86_64.fetch
  rw [pc]
  cases location : Discv5.Model.ByteEqual.X86_64.siteAt (s.rip - base).toNat with
  | none => rfl
  | some site =>
    have offset := List.find?_some location
    have eq : Discv5.Model.ByteEqual.X86_64.offsets[site.val]! = (s.rip - base).toNat := by simpa using offset
    have static : ∀ site : Fin 14, Discv5.Model.ByteEqual.X86_64.offsets[site.val]! + Discv5.Model.ByteEqual.X86_64.instructions[site.val]!.len ≤
        Discv5.Model.ByteEqual.Image.x86_64Bytes.length := by decide +kernel
    have fits := static site
    rw [eq] at fits
    have same := patch_keeps_site_bytes patch fits away
    change Discv5.Model.ByteEqual.X86_64.decode (imageBytes t.mem s.rip Discv5.Model.ByteEqual.X86_64.instructions[site.val]!.len) =
        Discv5.Model.ByteEqual.X86_64.decode (imageBytes s.mem s.rip Discv5.Model.ByteEqual.X86_64.instructions[site.val]!.len)
    rw [same]

private theorem peer_find_fetch {s t : Cpu} {a base : Val} {byte : BitVec 8}
    (patch : BytePatch s t a byte)
    (away : ∀ j < Discv5.NodeFind.Image.x86_64.length, base + BitVec.ofNat 64 j ≠ a)
    (nestedAway : ∀ j < Discv5.Model.ByteEqual.Image.x86_64Bytes.length, Discv5.NodeFind.X86_64.target base + BitVec.ofNat 64 j ≠ a) :
    Discv5.NodeFind.X86_64.fetch base t = Discv5.NodeFind.X86_64.fetch base s := by
  have pc : t.rip = s.rip := by rw [patch.1]
  unfold Discv5.NodeFind.X86_64.fetch
  have bytes : Discv5.NodeFind.X86_64.memoryImage base t.mem = Discv5.NodeFind.X86_64.memoryImage base s.mem :=
    patch_keeps_bytes patch away
  rw [pc, bytes, peer_equal_fetch patch nestedAway]

private theorem peer_fitsCaller_fetch {s t : Cpu} {a base : Val} {byte : BitVec 8}
    (patch : BytePatch s t a byte)
    (away : ∀ j < Discv5.IPFits.Image.x86_64.length, base + BitVec.ofNat 64 j ≠ a) :
    Discv5.IPFits.X86_64.fetchCaller base t = Discv5.IPFits.X86_64.fetchCaller base s := by
  have pc : t.rip = s.rip := by rw [patch.1]
  unfold Discv5.IPFits.X86_64.fetchCaller
  have bytes : Discv5.IPFits.X86_64.codeBytes t.mem base Discv5.IPFits.Image.x86_64.length = Discv5.IPFits.X86_64.codeBytes s.mem base Discv5.IPFits.Image.x86_64.length :=
    patch_keeps_bytes patch away
  rw [pc, bytes]

private theorem peer_distance_fetch {s t : Cpu} {a base : Val} {byte : BitVec 8}
    (patch : BytePatch s t a byte)
    (away : ∀ j < Discv5.LogDistance.X86_64.byteImage.length, base + BitVec.ofNat 64 j ≠ a) :
    Discv5.LogDistance.X86_64.fetch base t = Discv5.LogDistance.X86_64.fetch base s := by
  have pc : t.rip = s.rip := by rw [patch.1]
  unfold Discv5.LogDistance.X86_64.fetch
  have bytes : Discv5.LogDistance.X86_64.memoryImage base t.mem = Discv5.LogDistance.X86_64.memoryImage base s.mem :=
    patch_keeps_bytes patch away
  rw [pc, bytes]

private theorem peer_bucket_fetch {s t : Cpu} {a base : Val} {byte : BitVec 8}
    (patch : BytePatch s t a byte)
    (away : ∀ j < Discv5.Bucket.X86_64.image.length, base + BitVec.ofNat 64 j ≠ a)
    (nestedAway : ∀ j < Discv5.LogDistance.X86_64.byteImage.length, Discv5.Bucket.X86_64.target base + BitVec.ofNat 64 j ≠ a) :
    Discv5.Bucket.X86_64.fetch base t = Discv5.Bucket.X86_64.fetch base s := by
  have pc : t.rip = s.rip := by rw [patch.1]
  unfold Discv5.Bucket.X86_64.fetch
  have bytes : Discv5.Bucket.X86_64.memoryImage base t.mem = Discv5.Bucket.X86_64.memoryImage base s.mem :=
    patch_keeps_bytes patch away
  rw [pc, bytes, peer_distance_fetch patch nestedAway]

private theorem peer_count_fetch {s t : Cpu} {a base : Val} {byte : BitVec 8}
    (patch : BytePatch s t a byte)
    (away : ∀ j < Discv5.Model.NodeCount.Image.x86_64Bytes.length, base + BitVec.ofNat 64 j ≠ a) :
    Discv5.Model.NodeCount.X86_64.fetch base t = Discv5.Model.NodeCount.X86_64.fetch base s := by
  have pc : t.rip = s.rip := by rw [patch.1]
  unfold Discv5.Model.NodeCount.X86_64.fetch
  rw [pc]
  cases location : Discv5.Model.NodeCount.X86_64.siteAt (s.rip - base).toNat with
  | none => rfl
  | some site =>
    have offset := List.find?_some location
    have eq : Discv5.Model.NodeCount.X86_64.offsets[site.val]! = (s.rip - base).toNat := by simpa using offset
    have static : ∀ site : Fin 31, Discv5.Model.NodeCount.X86_64.offsets[site.val]! + (Discv5.Model.NodeCount.X86_64.instructionAt site).len ≤
        Discv5.Model.NodeCount.Image.x86_64Bytes.length := by decide +kernel
    have fits := static site
    rw [eq] at fits
    have same := patch_keeps_site_bytes patch fits away
    change Discv5.Model.NodeCount.X86_64.decode (imageBytes t.mem s.rip (Discv5.Model.NodeCount.X86_64.instructionAt site).len) =
        Discv5.Model.NodeCount.X86_64.decode (imageBytes s.mem s.rip (Discv5.Model.NodeCount.X86_64.instructionAt site).len)
    rw [same]

private theorem peer_zero_fetch {s t : Cpu} {a base : Val} {byte : BitVec 8}
    (patch : BytePatch s t a byte)
    (away : ∀ j < Discv5.Zero.X86_64.image.length, base + BitVec.ofNat 64 j ≠ a) :
    Discv5.Zero.X86_64.fetch base t = Discv5.Zero.X86_64.fetch base s := by
  have pc : t.rip = s.rip := by rw [patch.1]
  unfold Discv5.Zero.X86_64.fetch
  have bytes : Discv5.Zero.X86_64.memoryImage base t.mem = Discv5.Zero.X86_64.memoryImage base s.mem :=
    patch_keeps_bytes patch away
  rw [pc, bytes]

private theorem peer_copy_fetch {s t : Cpu} {a base : Val} {byte : BitVec 8}
    (patch : BytePatch s t a byte)
    (away : ∀ j < Discv5.Copy.Image.x86_64.length, base + BitVec.ofNat 64 j ≠ a) :
    Discv5.Copy.X86_64.fetch base t = Discv5.Copy.X86_64.fetch base s := by
  have pc : t.rip = s.rip := by rw [patch.1]
  unfold Discv5.Copy.X86_64.fetch
  have bytes : Discv5.Copy.X86_64.memoryImage base t.mem = Discv5.Copy.X86_64.memoryImage base s.mem :=
    patch_keeps_bytes patch away
  rw [pc, bytes]

private theorem peer_lan_fetch {s t : Cpu} {a base : Val} {byte : BitVec 8}
    (patch : BytePatch s t a byte)
    (away : ∀ j < Discv5.IPLAN.Image.x86_64.length, base + BitVec.ofNat 64 j ≠ a) :
    Discv5.IPLAN.X86_64.fetch base t = Discv5.IPLAN.X86_64.fetch base s := by
  have pc : t.rip = s.rip := by rw [patch.1]
  unfold Discv5.IPLAN.X86_64.fetch
  have bytes : Discv5.IPLAN.X86_64.memoryImage base t.mem = Discv5.IPLAN.X86_64.memoryImage base s.mem :=
    patch_keeps_bytes patch away
  rw [pc, bytes]

private theorem peer_prefix_fetch {s t : Cpu} {a base : Val} {byte : BitVec 8}
    (patch : BytePatch s t a byte)
    (away : ∀ j < Discv5.Model.PrefixEqual.Image.x86_64Bytes.length, base + BitVec.ofNat 64 j ≠ a) :
    Discv5.Model.PrefixEqual.X86_64.fetch base t = Discv5.Model.PrefixEqual.X86_64.fetch base s := by
  have pc : t.rip = s.rip := by rw [patch.1]
  unfold Discv5.Model.PrefixEqual.X86_64.fetch
  rw [pc]
  cases location : Discv5.Model.PrefixEqual.X86_64.siteAt (s.rip - base).toNat with
  | none => rfl
  | some site =>
    have offset := List.find?_some location
    have eq : Discv5.Model.PrefixEqual.X86_64.offsets[site.val]! = (s.rip - base).toNat := by simpa using offset
    have static : ∀ site : Fin 24, Discv5.Model.PrefixEqual.X86_64.offsets[site.val]! + Discv5.Model.PrefixEqual.X86_64.instructions[site.val]!.len ≤
        Discv5.Model.PrefixEqual.Image.x86_64Bytes.length := by decide +kernel
    have fits := static site
    rw [eq] at fits
    have same := patch_keeps_site_bytes patch fits away
    change Discv5.Model.PrefixEqual.X86_64.decode (imageBytes t.mem s.rip Discv5.Model.PrefixEqual.X86_64.instructions[site.val]!.len) =
        Discv5.Model.PrefixEqual.X86_64.decode (imageBytes s.mem s.rip Discv5.Model.PrefixEqual.X86_64.instructions[site.val]!.len)
    rw [same]

theorem linked_fetch_peer {g : Grants} {initial s t : Cpu} (entry : Entry g initial enr)
    {a : Val} {byte : BitVec 8} (outside : PeerOutside initial a) (patch : BytePatch s t a byte) :
    linkedFetch initial.rip t = linkedFetch initial.rip s := by
  have caller := peer_code_away entry outside (r := callerCode initial) (by simp [codeRegions])
  have child (c : Child) : ∀ j < childExtent c, childPC initial.rip c + BitVec.ofNat 64 j ≠ a := by
    have member : childCode initial c ∈ codeRegions initial := by cases c <;> simp [codeRegions]
    exact peer_code_away entry outside member
  have distance := peer_code_away entry outside (r := logCode initial) (by simp [codeRegions])
  have lan := peer_code_away entry outside (r := lanCode initial) (by simp [codeRegions])
  have prefixAway := peer_code_away entry outside (r := prefixCode initial) (by simp [codeRegions])
  have findEqual : Discv5.NodeFind.X86_64.target (childPC initial.rip .find) = childPC initial.rip .equal := by
    simp [Discv5.NodeFind.X86_64.target, childPC, childOffset, BitVec.sub_sub]
  have fitsFindEqual : ∀ j < Discv5.Model.ByteEqual.Image.x86_64Bytes.length,
      Discv5.NodeFind.X86_64.target (childPC initial.rip .find) + BitVec.ofNat 64 j ≠ a := by
    rw [findEqual]
    exact child .equal
  unfold linkedFetch Discv5.IPFits.X86_64.fetch
  rw [peer_caller_fetch (base := initial.rip) patch caller, peer_endpoint_fetch patch (child .endpoint),
    peer_equal_fetch patch (child .equal), peer_find_fetch patch (child .find) fitsFindEqual,
    peer_fitsCaller_fetch patch (child .fits), peer_lan_fetch (base := Discv5.IPFits.X86_64.lanTarget (childPC initial.rip .fits)) patch lan, peer_prefix_fetch (base := Discv5.IPFits.X86_64.prefixTarget (childPC initial.rip .fits)) patch prefixAway,
    peer_bucket_fetch patch (child .bucket) distance, peer_count_fetch patch (child .count),
    peer_zero_fetch patch (child .zero), peer_copy_fetch patch (child .copy)]

end Discv5.NodeAdd.X86_64
