import ImportedProofs.Discv5ChallengeNew.RISCV64.CallGrants
import ImportedProofs.Discv5MessageDecrypt.RISCV64.ChildPermission

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerPlatform SamePermission VirtualState)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.MessageDecrypt.RISCV64 (childView child_platform child_scoped child_virtual_state)

theorem child_owned_platform {scope : BorrowScope} {layout : TranslatedMemory}
    {ordinary : Addr → Prop} {entered : RegisterMachine} {initial : CPU}
    {owns : Addr → Prop}
    (platform : PeerPlatform layout ordinary entered initial)
    (ownership : ∀ a, scope.exclusive a → owns (layout.backing a)) :
    PeerPlatform (restrictOwnership layout owns) ordinary entered (childView scope initial) := by
  have restricted := child_platform (scope := scope) platform
  refine ⟨restricted.native, fun a h => restricted.ownsOrdinary a h.1, ?_⟩
  intro m s system rights frame view
  obtain ⟨fetch, data⟩ := restricted.ram m s system rights frame ⟨view.regs, view.ram⟩
  refine ⟨?_, ?_⟩
  · intro a n width aligned executable
    have proof := fetch a n width aligned executable
    exact ⟨proof.atBacking, proof.observedBytes, proof.consecutive⟩
  · intro bytes
    have grants := data bytes
    refine ⟨grants.profile, ?_, ?_⟩
    · intro reg delta width permit
      obtain ⟨translate, proof⟩ := grants.load reg delta width permit
      exact ⟨translate, ⟨proof.atBacking, proof.observedBytes, proof.consecutive⟩⟩
    · intro reg delta width permit
      obtain ⟨translate, scalar, proof⟩ := grants.store reg delta width permit
      refine ⟨translate, scalar, ⟨proof.observedBytes, ?_, proof.consecutive, proof.exclusive⟩⟩
      intro i within
      refine ⟨proof.ownedBytes i within, ?_⟩
      change owns (layout.backing (s.reg reg + delta.signExtend 64) + BitVec.ofNat 64 i)
      rw [← proof.consecutive i within]
      apply ownership
      have allowed : s.mem.canWrite (s.reg reg + delta.signExtend 64) width.bytes = true :=
        (Bool.and_eq_true_iff.mp permit).2
      have one := (allPerm_true_iff _ _ _ _).mp allowed i within
      rw [← rights] at one
      exact (child_scoped scope initial).write _ one

theorem peer_platform_rebase {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entered current : RegisterMachine} {initial view : CPU}
    (platform : PeerPlatform layout ordinary entered initial)
    (system : SystemRegistersAgree entered current)
    (permission : SamePermission initial view)
    (metadata : RAMFrame ordinary entered current) :
    PeerPlatform layout ordinary current view := by
  refine ⟨fun m agrees => platform.native m (system.trans agrees), platform.ownsOrdinary, ?_⟩
  intro m s agrees rights frame seen
  exact platform.ram m s (system.trans agrees) (fun a => (permission a).trans (rights a))
    (metadata.trans frame) seen

def randomWrites (linked : LinkedImage) (s : CPU) (a : Addr) : Prop :=
  let opened := Discv5.Random.RISCV64.entered linked s
  (Discv5.Random.RISCV64.wholeFrame opened).Contains a ∨
    (Discv5.Random.RISCV64.counterRegion opened).Contains a ∨
    (Discv5.Random.RISCV64.outputRegion opened).Contains a

def randomScope (linked : LinkedImage) (parent current : CPU) : BorrowScope where
  shared a := InLoans (readLoans linked parent) a
  exclusive := randomWrites linked current

theorem random_platform {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkedImage} {m : RegisterMachine} {parent current : CPU}
    (platform : PeerPlatform layout ordinary m current) :
    PeerPlatform
      (restrictOwnership layout (Discv5.Random.RISCV64.callerBacking layout linked current))
      ordinary m (childView (randomScope linked parent current) current) :=
  child_owned_platform platform fun a inside => ⟨a, inside, rfl⟩

theorem random_caller_backing_rights (layout : TranslatedMemory) (linked : LinkedImage)
    (s : CPU) (scope : BorrowScope) :
    Discv5.Random.RISCV64.callerBacking layout linked (childView scope s) =
      Discv5.Random.RISCV64.callerBacking layout linked s := by
  open Discv5.Random.RISCV64 in
  have sp : (entered linked (childView scope s)).reg 2 = (entered linked s).reg 2 :=
    (entry_registers linked (childView scope s)).1.trans (entry_registers linked s).1.symm
  open Discv5.Random.RISCV64 in
  have root : (entered linked (childView scope s)).reg 9 = (entered linked s).reg 9 :=
    (entry_registers linked (childView scope s)).2.1.trans (entry_registers linked s).2.1.symm
  open Discv5.Random.RISCV64 in
  have dest : (entered linked (childView scope s)).reg 18 = (entered linked s).reg 18 :=
    (entry_registers linked (childView scope s)).2.2.1.trans (entry_registers linked s).2.2.1.symm
  open Discv5.Random.RISCV64 in
  have length : (entered linked (childView scope s)).reg 19#5 = (entered linked s).reg 19#5 :=
    (entry_registers linked (childView scope s)).2.2.2.1.trans (entry_registers linked s).2.2.2.1.symm
  funext a
  simp only [Discv5.Random.RISCV64.callerBacking, Discv5.Random.RISCV64.wholeFrame,
    Discv5.Random.RISCV64.counterRegion, Discv5.Random.RISCV64.outputRegion,
    Discv5.Random.RISCV64.remaining, sp, root, dest, length]

theorem random_child_platform {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkedImage} {m : RegisterMachine} {parent current : CPU}
    (platform : PeerPlatform layout ordinary m current) :
    let child := childView (randomScope linked parent current) current
    PeerPlatform (restrictOwnership layout (Discv5.Random.RISCV64.callerBacking layout linked child))
      ordinary m child := by
  dsimp only
  rw [random_caller_backing_rights]
  exact random_platform platform

theorem random_child_view {layout : TranslatedMemory} {linked : LinkedImage}
    {m : RegisterMachine} {parent current : CPU} (view : VirtualState layout m current) :
    let child := childView (randomScope linked parent current) current
    VirtualState (restrictOwnership layout (Discv5.Random.RISCV64.callerBacking layout linked child))
      m child := by
  exact ⟨(child_virtual_state view).regs, (child_virtual_state view).ram⟩

end Discv5.ChallengeNew.RISCV64
