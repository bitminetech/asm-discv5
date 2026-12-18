import Proofs.Discv5ShellOpenARM64WindowsScratch

namespace Discv5.ShellOpen.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Windows
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Environment}
  {i : Slot} {n : Nat} {effects : List Receipt} {old : Option UInt32}

open Discv5.ShellClose.Windows (ResourceState)
open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellEndpoint (Sockaddr)

def StartupBytes (s : State) (c : Environment) : Prop :=
  ∀ version, c.replies.startup = .ok version → ∀ m : Memory,
    (applyWrites m (edits (scratch s).data c.startup)).read16 (scratch s).data = version

def NameBytes (s : State) (c : Environment) : Prop :=
  ∀ addr, c.replies.name = .ok addr → ∀ m : Memory,
    let a := (scratch s).address
    let updated := applyWrites m (c.name.patch ⟨a, (scratch s).length, 0⟩)
    updated.read16 a = (if addr.family = 2 then 2 else 23) ∧
    updated.read8 (a + 2#64) = addr.portHigh.toBitVec ∧
    updated.read8 (a + 3#64) = addr.portLow.toBitVec ∧
    (addr.family = 2#16 → updated.read32 (a + 4#64) = addr.ipv4 ∧
      updated.read32 (scratch s).length = 16) ∧
    (addr.family = 10#16 → updated.read64 (a + 8#64) = addr.ipv6Low ∧
      updated.read64 (a + 16#64) = addr.ipv6High ∧ updated.read32 (scratch s).length = 28)

def InScratch (s : State) (a : Address) : Prop :=
  ∃ k : Nat, k < 560 ∧ a = localBase s + BitVec.ofNat 64 k

theorem patch_inside (s : State) (c : Environment) (op : Operation) (ep : UDPEndpoint)
    (h : Socket) (item : Address × UInt8)
    (hit : item ∈ writes c.toExchange (request (scratch s) ep h op)) :
    InScratch s item.1 := by
  obtain ⟨a, b⟩ := item
  have inside := writesInside _ _ hit
  have atOff {off n : Nat} (fit : off + n ≤ 560)
      (valid : InSpan (localBase s + BitVec.ofNat 64 off) n a) : InScratch s a := by
    obtain ⟨i, eq⟩ := valid
    exact ⟨off + i.val, by omega, by rw [eq, BitVec.add_assoc, BitVec.ofNat_add]⟩
  cases op with
  | startup => exact atOff (off := 136) (n := 408) (by decide) inside
  | ioctl => exact atOff (off := 132) (n := 4) (by decide) inside
  | name =>
    rcases inside with left | right
    · obtain ⟨i, eq⟩ := left
      exact ⟨i.val, by omega, eq⟩
    · exact atOff (off := 128) (n := 4) (by decide) right
  | socket | setOption | bind | close | lastError | cleanup => exact inside.elim

private theorem stack_byte (e : Entry ep s) (w : Working s u v)
    (a : Address) (byte : UInt8) (inside : InScratch s a) :
    Working s (u.setMem (u.mem.write8 a byte.toBitVec)) v := by
  obtain ⟨k, hi, rfl⟩ := inside
  let p := localBase s + BitVec.ofNat 64 k
  have belongs : (frame s).Contains p := Discv5.Bucket.ARM64.offset_in
    (e.regions (frame s) (by simp [writableRegions])) (by change k < 624; omega)
  have write (a : Address) (ne : a ≠ p) : (u.mem.write8 p byte.toBitVec).cells a = u.mem.cells a := by
    simp [Memory.write8, ne]
  have fr := frame_bytes w.frame p [byte.toBitVec] (by
    intro j fit
    have zero : j = 0 := by change j < 1 at fit; omega
    subst j
    exact ⟨frame s, by simp [writableRegions], by simpa using belongs⟩)
  have saved : Saved s (u.setMem (u.mem.write8 p byte.toBitVec)) := by
    apply saved_after w.saved
    intro i hi'
    apply write
    intro same
    exact saved_not_scratch (s := s) (off := k) (width := 1) hi' (by omega)
      ⟨0, by decide, by simpa [p] using same⟩
  exact w.stackOnly e fr saved
    (fun a away => write a (fun eq => away (eq.symm ▸ belongs))) rfl rfl rfl rfl rfl

theorem patch_frame (e : Entry ep s) (w : Working s u v)
    (bytes : List (Address × UInt8)) (inside : ∀ pair ∈ bytes, InScratch s pair.1) :
    Working s (u.setMem (bytes.foldl (fun m p => m.write8 p.1 p.2.toBitVec) u.mem)) v := by
  induction bytes generalizing u with
  | nil => exact w
  | cons item tail ih =>
    have step := stack_byte e w item.1 item.2 (inside item (by simp))
    exact ih step (fun pair hit => inside pair (by simp [hit]))

theorem Site.memory (site : Site) :
    (site.finish s u c old).mem = applyWrites u.mem (writes c.toExchange (Windows.arguments u site.operation)) := by
  unfold finish resume
  rw [site.arguments]
  rfl

theorem Site.lowResult (site : Site) :
    (site.finish s u c old).readReg32 .x0 = (returned c.replies old site.operation).truncate 32 := by
  change (resultReg c site.operation old).truncate 32 = _
  unfold resultReg
  have low (hi : BitVec 32) (value : BitVec 64) :
      (hi ++ value.truncate 32).truncate 32 = value.truncate 32 := by bv_decide
  split
  · rfl
  · exact low _ _

theorem Site.keeps (site : Site) (r : BitVec 5) (lo : 19 ≤ r.toNat) (hi : r.toNat ≤ 29) :
    (site.finish s u c old).readReg64 (.gpr r) = u.readReg64 (.gpr r) := by
  have choices : r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 ∨ r = 29 := by
    revert hi lo r
    decide +kernel
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem Path.call (site : Site) (p : Path s c t u v site.index n effects old)
    (e : Entry ep s) (h : Socket) (args : arguments u site.operation = request (scratch s) ep h site.operation)
    (loan : NativeLoan s u site.operation) (licensed : site.operation = .lastError ↔ old.isSome = true) :
    Path s c t (site.finish s u c old) v site.next (n + 5)
      (effects ++ [receipt (scratch s) ep h c.toExchange old site.operation]) (pending c.replies site.operation) := by
  obtain ⟨_, run, length⟩ := invoke (c := c) e p.work.frame site p.pc p.work.running p.work.stack loan licensed
  obtain ⟨_, prior, len⟩ := p.run
  rw [args] at run
  refine ⟨?_, rfl, _, prior.append run, by rw [List.length_append, length]; omega⟩
  have writesSafe := patch_frame e p.work _ (patch_inside s c site.operation ep h)
  apply writesSafe.same
  · rw [site.memory, args]; rfl
  · exact p.work.running
  · rfl
  · rfl
  · rfl
  · rfl

end Discv5.ShellOpen.ARM64.Windows
