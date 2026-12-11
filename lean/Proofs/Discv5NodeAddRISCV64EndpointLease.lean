import Proofs.Discv5NodeAddRISCV64Prepare
import Proofs.Discv5SetEndpointRISCV64Endpoint
import Requirements.Discv5ENREndpointRISCV64

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.SetEndpoint.RISCV64 (mappedBytes_congr_at)

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

def endpointPlacement (p : Placement) (t : Machine) : Discv5.ENREndpoint.RISCV64.Placement :=
  ⟨view p t, p.physical, p.ordinary, p.writable⟩

theorem endpoint_text {base a : Address}
    (inside : (Discv5.ENREndpoint.RISCV64.code (childPC base .endpoint)).Contains a) : Text base a :=
  ⟨childCode base .endpoint, by simp [codeRegions], inside⟩

theorem endpoint_input {p : Placement} {s : Machine} {base a : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    (inside : (Discv5.ENREndpoint.RISCV64.input (enrBase s)).Contains a) : Readable p s a :=
  ⟨enrInput s, by simp [readRegions], enr_field_region entry inside⟩

theorem endpoint_output {p : Placement} {s : Machine} {base a : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    (inside : (Discv5.ENREndpoint.RISCV64.output (endpointBuffer s).base).Contains a) :
    Writable p s a :=
  ⟨stack s, by simp [writeRegions], (endpoint_buffer_geometry entry).2.2 a inside⟩

theorem endpoint_kept {p : Placement} {s t u : Machine}
    (old : Stable p s t) (child : Discv5.ENREndpoint.RISCV64.Kept t u) : Kept s u := by
  refine ⟨?_, child.tags.trans old.1.tags, child.output.trans old.1.effects,
    child.counter.trans old.1.cycles, child.choice.trans old.1.choices⟩
  intro r retained
  have childProtected : Discv5.ENREndpoint.RISCV64.volatile r = false := by
    cases r <;> first | rfl | contradiction
  exact (child.registers r childProtected).trans (old.1.registers r retained)

theorem endpoint_linux_boundary {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t) :
    Discv5.ENREndpoint.RISCV64.LinuxBoundary (endpointPlacement p t)
      (childPC base .endpoint) (enrBase s) (endpointBuffer s).base t := by
  let base' := childPC base .endpoint
  let src := enrBase s
  let dst := (endpointBuffer s).base
  let place := endpointPlacement p t
  let ChildStable := Discv5.ENREndpoint.RISCV64.Stable place base' src t
  have stable (u : Machine) (child : ChildStable u) : Stable p s u :=
    ⟨endpoint_kept frame.1 child.1, frame.1.2.trans child.2.1⟩
  have read_protected (u : Machine) (child : ChildStable u) {a : Address}
      (read : Discv5.ENREndpoint.RISCV64.leased src base' a) :
      (view p u).byteAt a = (view p t).byteAt a :=
    congrArg (fun o : Option (BitVec 8) => o.getD 0) (child.2.2 a read)
  have noOverlap {a : Address}
      (read : Discv5.ENREndpoint.RISCV64.leased src base' a)
      (write : (Discv5.ENREndpoint.RISCV64.output dst).Contains a) : False := by
    have st := (endpoint_buffer_geometry entry).2.2 a write
    rcases read with code | data
    · exact entry.stackApart (childCode base .endpoint) (by simp [codeRegions]) a st code
    · exact entry.stackApart (enrInput s) (by simp) a st (enr_field_region entry data)
  refine {
    user := (frame.1.1.registers .cur_privilege rfl).trans entry.platform.user
    profile := fun u child => entry.platform.profile u (stable u child).1
    fetchRAM := ?_
    dataRAM := ?_
    storeRAM := fun u child a w width align span =>
      entry.platform.writeRAM u (stable u child) a w (width.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr h)))
        (fun j hj => endpoint_output entry (span j hj)) align
    fetchContiguous := fun a w width span j hj =>
      entry.platform.fetchContiguous a w width (fun i hi => endpoint_text (span i hi)) j hj
    dataContiguous := fun a w width align span j hj =>
      entry.platform.readContiguous a w width (fun i hi => endpoint_input entry (span i hi)) align j hj
    storeContiguous := fun a w width align span j hj =>
      entry.platform.writeContiguous a w width (fun i hi => endpoint_output entry (span i hi)) align j hj
    ordinaryBacking := ?_
    noAlias := ?_
    protectedSeparate := fun _ read write => noOverlap read write
    unmasked := fun u child a inside =>
      entry.platform.addressUnmasked u (stable u child) a (endpoint_input entry inside)
    dataProfile := fun u child => entry.platform.dataProfile u (stable u child)
    executeGrant := fun a inside => (entry.platform.execGrant a (endpoint_text inside)).1
    readGrant := fun a inside => (entry.platform.readGrant a (endpoint_input entry inside)).1
    writeGrant := fun a inside => (entry.platform.writeGrant a (endpoint_output entry inside)).1
  }
  · intro u child a w width span
    have ram := entry.platform.fetchRAM u (stable u child) a w width (fun j hj => endpoint_text (span j hj))
    have bytes := mappedBytes_congr_at a w (fun j hj => read_protected u child (.inl (span j hj)))
    exact ⟨ram.1, ram.2.trans (congrArg (fun b => EStateM.Result.ok (Sail.Ok b) u) bytes)⟩
  · intro u child a w width align span
    have ram := entry.platform.readRAM u (stable u child) a w (.inr width)
      (fun j hj => endpoint_input entry (span j hj)) align
    have bytes := mappedBytes_congr_at a w (fun j hj => read_protected u child (.inr (span j hj)))
    exact ⟨ram.1, ram.2.trans (congrArg (fun b => EStateM.Result.ok (Sail.Ok b) u) bytes)⟩
  · intro a owns
    rcases owns with (code | data) | write
    · exact (entry.platform.execGrant a (endpoint_text code)).2
    · exact (entry.platform.readGrant a (endpoint_input entry data)).2
    · exact (entry.platform.writeGrant a (endpoint_output entry write)).2
  · intro a b write access distinct
    have owned := endpoint_output entry write
    rcases access with (code | data) | output
    · exact entry.platform.codeSeparate a b owned (endpoint_text code)
    · exact entry.platform.backingSeparate a b distinct owned (.inl (endpoint_input entry data))
    · exact entry.platform.backingSeparate a b distinct owned (.inr (endpoint_output entry output))

theorem endpoint_image {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t) :
    Loaded p t (childPC base .endpoint) Discv5.ENREndpoint.RISCV64.imageBytes := by
  intro i hi
  have fit : i < (childCode base .endpoint).size := by
    have len : Discv5.ENREndpoint.RISCV64.imageBytes.length ≤ 112 := by decide +kernel
    change i < 112
    omega
  have own : (childCode base .endpoint).Contains (childPC base .endpoint + BitVec.ofNat 64 i) :=
    Discv5.RISCV64.LinkedFetch.offset_in_region (entry.textValid (childCode base .endpoint) (by simp [codeRegions])) fit
  exact (code_unchanged entry frame (endpoint_text own)).trans (entry.childLoaded .endpoint i hi)

theorem endpoint_entry_at {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (pc : t.regs.get? .PC = some (childPC base .endpoint))
    (link : t.regs.get? .x1 = some (resumePC base 38))
    (input : t.regs.get? .x10 = some (enrBase s))
    (output : t.regs.get? .x11 = some (endpointBuffer s).base)
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (full : ∃ rf, Discv5.ENREndpoint.RISCV64.agrees t rf) :
    Discv5.ENREndpoint.RISCV64.Entry (endpointPlacement p t) t := by
  have pcEq : Discv5.ENREndpoint.RISCV64.pc t = childPC base .endpoint := by
    simp [Discv5.ENREndpoint.RISCV64.pc, pc]
  have linkEq : Discv5.ENREndpoint.RISCV64.link t = resumePC base 38 := by
    simp [Discv5.ENREndpoint.RISCV64.link, link]
  have inputEq : Discv5.ENREndpoint.RISCV64.source t = enrBase s := by
    simp [Discv5.ENREndpoint.RISCV64.source, input]
  have outputEq : Discv5.ENREndpoint.RISCV64.destination t = (endpointBuffer s).base := by
    simp [Discv5.ENREndpoint.RISCV64.destination, output]
  have low := entry.codeBelow
  have align := entry.alignment
  have valid := entry.textValid (callerCode base) (by simp [codeRegions])
  change base.toNat + 356 ≤ 2^64 at valid
  have ret : (resumePC base 38).toNat = base.toNat + 42 := by
    unfold resumePC
    rw [BitVec.toNat_add]
    change (base.toNat + 42) % 2^64 = base.toNat + 42
    rw [Nat.mod_eq_of_lt (by omega)]
  have child : (childPC base .endpoint).toNat = base.toNat - 1840 := by
    unfold childPC
    exact BitVec.toNat_sub_of_le (show 1840 ≤ base.toNat by omega)
  refine {
    boundary := by rw [pcEq,inputEq,outputEq]; exact endpoint_linux_boundary entry frame
    image := by rw [pcEq]; exact endpoint_image entry frame
    width := by rw [pcEq]; exact entry.textValid (childCode base .endpoint) (by simp [codeRegions])
    alignment := by rw [pcEq,child]; omega
    inputExtent := by rw [inputEq]; exact entry.readValid (enrInput s) (by simp [readRegions])
    outputExtent := by rw [outputEq]; exact (endpoint_buffer_geometry entry).1
    inputAlignment := by rw [inputEq]; exact entry.enrAligned
    outputAlignment := by rw [outputEq]; exact (endpoint_buffer_geometry entry).2.1
    sp := ?_
    initialPC := by rw [pcEq]; exact pc
    fullRegs := full
    returnAligned := by rw [linkEq]; apply halfword_aligned_of_toNat; rw [ret]; omega
    returnOutside := ?_
    returnExecutable := ?_
  }
  · refine ⟨_, sp, ?_⟩
    rw [local_stack_nat entry]
    have aligned := entry.stackAligned
    have enough := entry.stackBelow
    omega
  · rw [pcEq, linkEq]
    change ¬((childPC base .endpoint).toNat ≤ (resumePC base 38).toNat ∧
      (resumePC base 38).toNat < (childPC base .endpoint).toNat + 112)
    rw [child, ret]
    omega
  · rw [linkEq]
    have own : (callerCode base).Contains (resumePC base 38) :=
      Discv5.RISCV64.LinkedFetch.offset_in_region (entry.textValid (callerCode base) (by simp [codeRegions]))
        (show 42 < 356 by decide)
    exact (entry.platform.execGrant _ ⟨callerCode base, by simp [codeRegions], own⟩).1

theorem enr_input_unchanged {p : Placement} {s t : Machine} {base a : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (input : (enrInput s).Contains a) :
    (view p t).byteAt a = (view p s).byteAt a := by
  apply Frame.inputByte entry frame ⟨enrInput s, by simp [readRegions], input⟩
  rintro ⟨r, member, written⟩
  simp only [writeRegions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact entry.stackApart (enrInput s) (by simp) a written input
  · exact entry.outputApart (tableLoan p s) (by simp) (enrInput s) (by simp) a written input
  · exact entry.outputApart (refreshLoan p s) (by simp) (enrInput s) (by simp) a written input

theorem endpoint_fields_unchanged {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t) :
    Discv5.ENREndpoint.RISCV64.fields (view p t) (enrBase s) =
    Discv5.ENREndpoint.RISCV64.fields (view p s) (enrBase s) := by
  have valid := entry.readValid (enrInput s) (by simp [readRegions])
  have eq (offset width : Nat) (fit : offset + width ≤ 128) :
      mappedBytes (view p t) (enrBase s + BitVec.ofNat 64 offset) width =
      mappedBytes (view p s) (enrBase s + BitVec.ofNat 64 offset) width := by
    apply mappedBytes_congr_at
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply enr_input_unchanged entry frame
    exact Discv5.RISCV64.LinkedFetch.offset_in_region valid (show offset + j < 128 by omega)
  unfold Discv5.ENREndpoint.RISCV64.fields
  rw [eq 120 8 (by decide), eq 80 4 (by decide), eq 88 8 (by decide),
    eq 96 8 (by decide), eq 104 8 (by decide), eq 112 8 (by decide)]

end Discv5.NodeAdd.RISCV64
