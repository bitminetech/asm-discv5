import Requirements.Discv5ShellCloseX86_64MacOS
import Proofs.Discv5BucketX86_64Execute
import Proofs.Discv5ENREndpointX86_64Memory

namespace Discv5.ShellClose.X86_64.MacOS
open X86 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable)
open Discv5.ShellClose.MacOS (Completion)
open Discv5.ShellNow.X86_64.MacOS (fetch)
open Discv5.ENREndpoint.X86_64 (region_offset)

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

def Stable (s : Cpu) (mem : Mem) : Prop :=
  ∀ r ∈ code s.rip, ∀ a, r.Contains a → mem.read a = s.mem.read a

def Site.delta (site : Site) : Val :=
  match site with
  | .wrapper _ => BitVec.ofNat 64 site.offset
  | .stub => 40 + 0x55ee
  | .helper _ => 40 + 0x55ee + 0xe8 + BitVec.ofNat 64 site.offset
  | .common _ => 40 + 0x55ee + 0xe8 - 0x4c + BitVec.ofNat 64 site.offset

theorem Site.address_delta (base : Val) (site : Site) : site.address base = base + site.delta := by
  cases site <;>
    simp only [Site.address, Site.start, Site.delta, stubPC, helperPC, commonPC, resume,
      BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · rfl

private theorem Site.delta_inj (i j : Site) (same : i.delta = j.delta) : i = j := by
  revert same
  cases i <;> cases j <;>
    first
    | decide +kernel
    | rename_i i j; revert i j; decide +kernel
    | rename_i i; revert i; decide +kernel

theorem Site.unique (base : Val) (i j : Site) (same : i.address base = j.address base) : i = j := by
  apply Site.delta_inj
  simpa only [Site.address_delta, BitVec.add_right_inj] using same

theorem Site.mem_segments (base : Val) (site : Site) :
    (site.start base, site.section) ∈ segments base := by
  cases site <;> simp [segments, Site.start, Site.section]

theorem Site.region (base : Val) (site : Site) :
    Region.mk (site.start base) site.section.length ∈ code base :=
  List.mem_map.mpr ⟨_, site.mem_segments base, rfl⟩

theorem Site.width_pos (site : Site) : 0 < site.width := by
  cases site <;> first | decide +kernel | rename_i i; revert i; decide +kernel

theorem site_contains {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (site : Site) :
    (Region.mk (site.start s.rip) site.section.length).Contains (site.address s.rip) :=
  region_offset _ (entry.stable _ (List.mem_append_left _ (site.region s.rip))) _
    (by have := site.fits; have := site.width_pos; change site.offset < site.section.length; omega)

theorem fetchSite {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s u : Cpu} (entry : Entry g loader owned table s) (stable : Stable s u.mem)
    (site : Site) (pc : u.rip = site.address s.rip) : fetch u site.width = site.bytes := by
  have len := site.fits
  unfold Site.bytes
  apply List.ext_getElem
  · simp [fetch, List.length_take, List.length_drop]
    omega
  · intro j inFetch _
    have jn : j < site.width := by simpa [fetch] using inFetch
    have atByte : site.offset + j < site.section.length := by omega
    simp only [fetch, List.getElem_map, List.getElem_range, pc, Site.address, List.getElem_take, List.getElem_drop]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have inCode := region_offset _ (entry.stable _ (List.mem_append_left _ (site.region s.rip))) _ atByte
    rw [stable _ (site.region s.rip) _ inCode,
      entry.loaded _ _ (site.mem_segments s.rip) _ atByte, getElem!_pos site.section _ atByte]
    exact UInt8.ofNat_toNat ..

theorem executeSite {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s u t : Cpu} (entry : Entry g loader owned table s)
    (site : Site) (live : u.ms = none) (stable : Stable s u.mem) (pc : u.rip = site.address s.rip)
    (effect : step site.opcode u = t) :
    Prefix s.rip (continuation s) loader regs c u [observe u site.opcode] t := by
  have before : u.rip ≠ continuation s := by
    intro eq
    exact (entry.executableReturns _ (by simp)).2.2 _ (site.region s.rip)
      ((pc.symm.trans eq) ▸ site_contains entry site)
  exact .next (.instruction site live before pc (fetchSite entry stable site pc)) (effect ▸ .empty _)

theorem Prefix.append {base stop : Val} {loader : Loader} {regs : Registers} {c : Completion}
    {s u t : Cpu} {first last : List Observation}
    (a : Prefix base stop loader regs c s first u) (b : Prefix base stop loader regs c u last t) :
    Prefix base stop loader regs c s (first ++ last) t := by
  induction a with
  | empty => exact b
  | next step _ rest => exact .next step (rest b)

theorem Step.beforeReturn {base stop : Val} {loader : Loader} {regs : Registers} {c : Completion}
    {s t : Cpu} {event : Observation} (step : Step base stop loader regs c s event t) : s.rip ≠ stop := by
  cases step <;> assumption

private theorem notBoundary {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (site : Site) :
    site.address s.rip ≠ loader.closeAPI ∧ site.address s.rip ≠ loader.binderAPI := by
  constructor
  · intro h
    exact (entry.executableReturns _ (by simp)).2.2 _ (site.region s.rip) (h ▸ site_contains entry site)
  · intro h
    exact (entry.executableReturns _ (by simp)).2.2 _ (site.region s.rip) (h ▸ site_contains entry site)

private theorem distinctImports {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) : loader.binderAPI ≠ loader.closeAPI := by
  have apart := entry.distinctReturns
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at apart
  exact Ne.symm apart.2.1

theorem Step.unique {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s u t v : Cpu} {a b : Observation}
    (entry : Entry g loader owned table s)
    (first : Step s.rip (continuation s) loader regs c u a t)
    (other : Step s.rip (continuation s) loader regs c u b v) : a = b ∧ t = v := by
  cases first with
  | instruction site _ _ pc _ =>
    cases other with
    | instruction next _ _ there _ =>
      have same := Site.unique s.rip site next (pc.symm.trans there)
      subst next
      exact ⟨rfl,rfl⟩
    | bind _ _ api _ => exact False.elim ((notBoundary entry site).2 (pc.symm.trans api))
    | close _ _ api _ => exact False.elim ((notBoundary entry site).1 (pc.symm.trans api))
  | bind _ _ api _ =>
    cases other with
    | instruction site _ _ pc _ => exact False.elim ((notBoundary entry site).2 (pc.symm.trans api))
    | bind => exact ⟨rfl,rfl⟩
    | close _ _ there _ => exact False.elim (distinctImports entry (api.symm.trans there))
  | close _ _ api _ =>
    cases other with
    | instruction site _ _ pc _ => exact False.elim ((notBoundary entry site).1 (pc.symm.trans api))
    | bind _ _ there _ => exact False.elim (distinctImports entry (there.symm.trans api))
    | close => exact ⟨rfl,rfl⟩

theorem Returned.unique {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s u t v : Cpu} {a b : List Observation}
    (entry : Entry g loader owned table s)
    (first : Returned s.rip (continuation s) loader regs c u a t)
    (other : Returned s.rip (continuation s) loader regs c u b v) : a = b ∧ t = v := by
  obtain ⟨steps, returned⟩ := first
  induction steps generalizing b v with
  | empty =>
    rcases other with ⟨steps, _⟩
    cases steps with
    | empty => exact ⟨rfl,rfl⟩
    | next step _ => exact False.elim (step.beforeReturn returned)
  | next step tail rest =>
    rcases other with ⟨steps, link⟩
    cases steps with
    | empty => exact False.elim (step.beforeReturn link)
    | next other suffix =>
      obtain ⟨rfl,rfl⟩ := step.unique entry other
      obtain ⟨rfl,rfl⟩ := rest ⟨suffix,link⟩ returned
      exact ⟨rfl,rfl⟩

end Discv5.ShellClose.X86_64.MacOS
