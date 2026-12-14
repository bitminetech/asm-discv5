import Models.Discv5ShellSendX86_64WindowsEntry
import Proofs.Discv5ShellSendX86_64WindowsCalls
import Proofs.Discv5ShellSockaddrX86_64Fetch
import Proofs.Discv5ENREndpointX86_64Memory

namespace Discv5.ShellSend.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellSend.X86_64.Linux (eventRegion)
open Discv5.ENREndpoint.X86_64 (region_offset)
open Discv5.Bucket.X86_64 (read_word_unchanged)

set_option maxRecDepth 4000


def Site.blockBase (base : Val) : Site → Val
  | .thunk name => thunkPC base name
  | .wrapper _ => base

def Site.blockImage : Site → List UInt8
  | .thunk name => thunkImage name
  | .wrapper _ => wrapperImage

def Site.blockOffset : Site → Nat
  | .thunk _ => 0
  | .wrapper i => windowsOffsets[i.val]!

def Site.region (base : Val) (site : Site) : Region :=
  ⟨site.blockBase base, site.blockImage.length⟩

theorem Site.ripBlock (base : Val) (site : Site) :
    site.address base = site.blockBase base + BitVec.ofNat 64 site.blockOffset := by
  cases site with
  | thunk => simp [Site.address, Site.blockBase, Site.blockOffset]
  | wrapper => rfl

theorem wrapper_bytes_fits (i : WrapperSite) :
    windowsOffsets[i.val]! + width i ≤ wrapperImage.length ∧ 0 < width i := by
  revert i
  decide +kernel

theorem Site.fits (site : Site) : site.blockOffset + site.bytes.length ≤ site.blockImage.length := by
  cases site with
  | thunk name => cases name <;> decide +kernel
  | wrapper i =>
    simpa only [Site.blockOffset, Site.bytes, Site.blockImage, siteBytes, List.length_take, List.length_drop, Nat.min_eq_left
      (show width i ≤ wrapperImage.length - windowsOffsets[i.val]! by
        have := (wrapper_bytes_fits i).1
        omega)] using (wrapper_bytes_fits i).1

theorem Site.positive (site : Site) : 0 < site.bytes.length := by
  cases site with
  | thunk name => cases name <;> decide +kernel
  | wrapper i =>
    simp only [Site.bytes, siteBytes, List.length_take, List.length_drop, Nat.min_eq_left
      (show width i ≤ wrapperImage.length - windowsOffsets[i.val]! by
        have := (wrapper_bytes_fits i).1
        omega), (wrapper_bytes_fits i).2]

theorem Site.bytes_get (site : Site) (i : Nat) (fit : i < site.bytes.length) :
    site.bytes[i] = site.blockImage[site.blockOffset + i]'(by have := site.fits; omega) := by
  cases site with
  | thunk name => simp [Site.bytes, Site.blockImage, Site.blockOffset]
  | wrapper idx => simp [Site.bytes, Site.blockImage, Site.blockOffset, siteBytes]

theorem Site.codeMem (base : Val) (site : Site) : site.region base ∈ textRegions base := by
  cases site with
  | thunk name => cases name <;> simp [Site.region, Site.blockBase, Site.blockImage, textRegions, thunkCode, thunkImage]
  | wrapper => simp [Site.region, Site.blockImage, Site.blockBase, textRegions, wrapperCode]

theorem ScopedEntry.site_loaded {api g table socket act s} (entry : ScopedEntry api g table socket act s)
    (site : Site) : loadedAt s.mem (site.blockBase s.rip) site.blockImage := by
  cases site with
  | thunk name => exact entry.thunkLoaded name
  | wrapper => exact entry.wrapperLoaded

theorem ScopedEntry.stable {api g table socket act s} (entry : ScopedEntry api g table socket act s)
    (r : Region) (member : r ∈ textRegions s.rip ++ inputRegions s act) (a : Val)
    (inside : r.Contains a) : ¬mayWrite api s a := by
  rintro (stack | event)
  · exact entry.writesSeparate _ (by simp [writableRegions]) _ member _ stack inside
  · exact entry.writesSeparate _ (by simp [writableRegions]) _ member _ event inside

theorem ScopedEntry.site_byte {api g table socket act s} (entry : ScopedEntry api g table socket act s)
    (site : Site) (i : Nat) (fit : i < site.bytes.length) :
    (site.region s.rip).Contains (site.address s.rip + BitVec.ofNat 64 i) := by
  rw [site.ripBlock, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply region_offset _ (entry.textValid _ (site.codeMem s.rip))
  change site.blockOffset + i < site.blockImage.length
  have := site.fits
  omega

theorem ScopedEntry.fetch_exact {api g table socket act s t} (entry : ScopedEntry api g table socket act s)
    (frame : Frame api s t) (site : Site) (pc : t.rip = site.address s.rip) :
    fetch t site = site.bytes := by
  apply List.ext_getElem
  · simp [fetch]
  · intro i _ fit
    simp only [fetch, List.getElem_map, List.getElem_range, pc]
    rw [frame _ (entry.stable _ (List.mem_append_left _ (site.codeMem s.rip)) _
      (entry.site_byte site i fit)), site.ripBlock, BitVec.add_assoc, ← BitVec.ofNat_add]
    have within : site.blockOffset + i < site.blockImage.length := by
      have := site.fits
      omega
    rw [entry.site_loaded site _ within, getElem!_pos site.blockImage (site.blockOffset + i) within, site.bytes_get]

theorem ScopedEntry.userStep {api g table socket act s t u} (entry : ScopedEntry api g table socket act s)
    (frame : Frame api s t) (site : Site) (pc : t.rip = site.address s.rip)
    (live : t.ms = none) (exec : step site.instruction t = u) (p : Phase) :
    Edge api g table socket s.rip (continuation s) p t [.ordinary (observe t site.instruction)] [] p u := by
  have away : t.rip ≠ continuation s := by
    intro same
    have emp := (entry.outsideReturns (continuation s) (by simp)).2.2 _ (site.codeMem s.rip)
    apply emp
    rw [← same, pc]
    have inside := entry.site_byte site 0 site.positive
    change (site.region s.rip).Contains (site.address s.rip + 0#64) at inside
    simpa only [BitVec.add_zero] using inside
  exact .instruction site live away pc (entry.fetch_exact frame site pc) exec

theorem ScopedEntry.slot_value {api g table socket act s t} (entry : ScopedEntry api g table socket act s)
    (frame : Frame api s t) (name : Import) :
    t.mem.readSize .q (slotPC s.rip name) = (match name with
      | .sendto => api.sendto
      | .lastError => api.lastError) := by
  have slot : importSlot s.rip name ∈ inputRegions s act := by cases name <;> simp [inputRegions]
  have valid := entry.dataValid _ (List.mem_append_left _ slot)
  have same : t.mem.readSize .q (slotPC s.rip name) = s.mem.readSize .q (slotPC s.rip name) := by
    apply read_word_unchanged
    intro i bound
    exact frame _ (entry.stable _ (List.mem_append_right _ slot) _ (region_offset _ valid i bound))
  rw [same]
  cases name with
  | sendto => exact entry.sendSlot
  | lastError => exact entry.errorSlot


def importSite : Import → WrapperSite
  | .sendto => ⟨30, by decide⟩
  | .lastError => ⟨33, by decide⟩

theorem ScopedEntry.reachesBoundImport {api g table socket act initial caller}
    (entry : ScopedEntry api g table socket act initial) (name : Import) (live : caller.ms = none)
    (stable : Frame api initial caller) (pc : caller.rip = initial.rip + BitVec.ofNat 64 (callOffset name))
    (callSlotWithin : ∀ i < 8,
      (frame initial.regs.rsp).Contains (caller.regs.rsp - 8 + BitVec.ofNat 64 i))
    (p : Phase) :
    ∃ t, Replay api g table socket initial.rip (continuation initial) p caller
      [.ordinary ⟨caller.rip, 5, none, some (caller.regs.rsp - 8, 8)⟩,
       .ordinary ⟨thunkPC initial.rip name, 6, some (slotPC initial.rip name, 8), none⟩] [] p t ∧
      t = (caller.push .q (returnPC initial.rip name)).setRip (api.address name) ∧
      Frame api initial t ∧ t.mem.readSize .q t.regs.rsp = returnPC initial.rip name := by
  let site := Site.wrapper (importSite name)
  have opcode : site.instruction = ⟨.call (.rel (rel32 name)), 5⟩ := by cases name <;> rfl
  have start : caller.rip = site.address initial.rip := by rw [pc]; cases name <;> rfl
  have member := (Site.thunk name).codeMem initial.rip
  have into := entry.site_byte (.thunk name) 0 (Site.thunk name).positive
  change ((Site.thunk name).region initial.rip).Contains (thunkPC initial.rip name + 0#64) at into
  rw [BitVec.add_zero] at into
  have canonicalThunk := (entry.codeGrant _ member _ into).2
  let u := (caller.push .q (returnPC initial.rip name)).setRip (thunkPC initial.rip name)
  have stepCall : step site.instruction caller = u := by
    rw [opcode]
    exact import_call_step _ _ _ live pc canonicalThunk
  have first := entry.userStep stable site start live stepCall p
  have keep : Frame api initial u := by
    intro a outside
    change (caller.mem.writeN (caller.regs.rsp - 8) (returnPC initial.rip name) 8).read a = _
    rw [Discv5.Bucket.X86_64.writeN_outside, stable a outside]
    intro i fits equal
    exact outside (.inl (equal ▸ callSlotWithin i fits))
  have native : canonical (api.address name) = true :=
    (entry.outsideReturns _ (by cases name <;> simp [APIs.address])).1
  have target : u.mem.readSize .q (slotPC initial.rip name) = api.address name := by
    rw [entry.slot_value keep name]
    cases name <;> rfl
  have jumped := jump_import initial.rip name u (api.address name) live rfl target native
  have second := entry.userStep keep (.thunk name) rfl live jumped p
  rw [opcode] at first
  exact ⟨_, .extend first (.extend second (.empty _ _)), rfl, keep,
    Discv5.Bucket.X86_64.read_write_word _ _ _⟩

end Discv5.ShellSend.X86_64.Windows
