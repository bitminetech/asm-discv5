import Proofs.Discv5ShellOpenARM64MacOSBind

namespace Discv5.ShellOpen.ARM64.MacOS

open Arm64 Discv5.Baseline

variable [host : Host]
open Discv5.ShellOpen.MacOS
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Environment}
  {i : Slot} {n : Nat} {effects : List Receipt}

open Discv5.ShellClose.Windows (ResourceState)
open Discv5.ShellEndpoint (Sockaddr)

def NameBytes (s : State) (c : Environment) : Prop :=
  ∀ addr, c.replies.name = .ok addr → ∀ m : Memory,
    let a := (scratch s).address
    let updated := applyWrites m (c.name.patch ⟨a, (scratch s).length, 0#64⟩)
    updated.read8 (a + 1#64) = (if addr.family = 2 then 2 else 30) ∧
    updated.read8 (a + 2#64) = addr.portHigh.toBitVec ∧
    updated.read8 (a + 3#64) = addr.portLow.toBitVec ∧
    (addr.family = 2#16 → updated.read32 (a + 4#64) = addr.ipv4 ∧ updated.read8 a = 16 ∧
      updated.read32 (scratch s).length = 16) ∧
    (addr.family = 10#16 → updated.read64 (a + 8#64) = addr.ipv6Low ∧
      updated.read64 (a + 16#64) = addr.ipv6High ∧ updated.read8 a = 28 ∧ updated.read32 (scratch s).length = 28)

open Discv5.ShellOpen.Linux (allocated)

def NameMemory (s z : State) (c : Environment) : Prop :=
  ∃ m, z.mem = applyWrites m (c.name.patch ⟨(scratch s).address, (scratch s).length, 0#64⟩)

omit host in
theorem byte_commute (m : Memory) {a b : Address} (x y : BitVec 8) (ne : a ≠ b) :
    (m.write8 a x).write8 b y = (m.write8 b y).write8 a x := by
  apply Memory.ext
  funext p
  by_cases eq : p = a
  · subst p
    simp [Memory.write8, Memory.rawPerm, ne]
  · simp [Memory.write8, Memory.rawPerm, ne.symm, eq]

theorem patch_commute (e : Entry ep s) (m : Memory) (edits : List (Address × UInt8))
    (safe : ∀ p ∈ edits, InScratch s p.1) (value : BitVec 32) :
    (applyWrites m edits).write32 host.tls value = applyWrites (m.write32 host.tls value) edits := by
  induction edits generalizing m with
  | nil => rfl
  | cons pair tail ih =>
    have apart (i : Nat) (hi : i < 4) : pair.1 ≠ host.tls + BitVec.ofNat 64 i := by
      obtain ⟨j,_,hj,eq⟩ := safe pair (by simp)
      intro same
      have inside : (frame s).Contains pair.1 := by
        rw [eq]
        exact Discv5.Bucket.ARM64.offset_in (e.regions _ (by simp [readableRegions])) (by change j < 208; omega)
      rw [same] at inside
      exact errno_away e (by simp [callerWrites]) inside (errno_inside e hi)
    change (applyWrites (m.write8 pair.1 pair.2.toBitVec) tail).write32 _ _ =
      applyWrites ((m.write32 _ _).write8 pair.1 pair.2.toBitVec) tail
    rw [ih _ (fun p hit => safe p (by simp [hit]))]
    congr 1
    dsimp only [Memory.write32]
    rw [byte_commute _ _ _ (apart 0 (by decide)), byte_commute _ _ _ (apart 1 (by decide)),
      byte_commute _ _ _ (apart 2 (by decide)), byte_commute _ _ _ (apart 3 (by decide))]

theorem nameMemory (e : Entry ep s)
    (args : arguments (gate s u c .name) .name = request (scratch s) ep (allocated c.replies) .name) :
    NameMemory s (finish s u c .name) c := by
  let g := gate s u c .name
  refine ⟨g.mem.write32 host.tls (errno c.toExchange .name), ?_⟩
  unfold finish resume
  rw [args]
  exact patch_commute e g.mem _ (patch_inside s c .name ep (allocated c.replies)) _

end Discv5.ShellOpen.ARM64.MacOS
