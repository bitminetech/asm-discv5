import Proofs.Discv5IDVerifyRISCV64Local
import ImportedProofs.Discv5ReseedRISCV64.ObservationGrant
import ImportedProofs.Discv5ReseedRISCV64.CopyObservation

namespace Discv5.IDVerify.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Encoding)
open Discv5.Reseed.RISCV64
  (TranslatedMemory PeerWrite ObservationGranted grantFetches grantData)

theorem observation_within {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    {bytes : Nat} {a : Access} (grant : ObservationGranted layout m s bytes a) :
    a.Within layout.observed := by
  cases a with
  | fetch address width => exact grant.2.observedBytes
  | read address width => exact grant.2.observedBytes
  | write address width => exact grant.2.2.observedBytes

theorem long_instruction_scalar {s : CPU} {encoding : Encoding}
    (bits : instructionBits s.mem s.pc = encoding.fetchResult) (wide : encoding.width ≠ 2) :
    isRVC (s.mem.read16 s.pc) = false := by
  cases encoding with
  | compressed low => simp [Encoding.width] at wide
  | base full =>
    cases h : isRVC (s.mem.read16 s.pc)
    · rfl
    · rw [instructionBits, h, if_pos rfl] at bits
      cases bits

theorem ScheduledLocal.within {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkLayout} {base : Addr} {m final : RegisterMachine} {peers code trace}
    (path : ScheduledLocal layout ordinary linked base m peers code trace final) :
    ∀ a ∈ trace, a.Within layout.observed := by
  induction path with
  | nil => simp
  | @cons before next final peer peers site tail remaining s op _ atSite fetch permissions _ _ _ _ ih =>
    have long := long_instruction_scalar atSite.bits
    intro a member
    rcases List.mem_append.mp member with head | later
    · rcases List.mem_append.mp head with instruction | data
      · exact observation_within (grantFetches fetch atSite.executable atSite.even long _ instruction)
      · exact observation_within (grantData atSite.valid permissions atSite.data _ data)
    · exact ih _ later

theorem observation_disjoint {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {a : Access} (within : a.Within layout.observed) (peer : PeerWrite layout ordinary) :
    a.Within (fun address => layout.backing address ≠ peer.physical) :=
  fun i fit => peer.apart _ (within i fit)

open Discv5.Copy.RISCV64 (Placement Entry Call codeRegion input output) in
theorem native_copy_within {layout : TranslatedMemory} {p : Placement} {base : Addr}
    {start final : RegisterMachine} {events : List Discv5.Copy.RISCV64.Access}
    (entry : Entry p base start) (ran : Call base start final events)
    (code : ∀ a, (codeRegion base).Contains a → layout.observed a)
    (source : ∀ a, (input start).Contains a → layout.observed a)
    (target : ∀ a, (output start).Contains a → layout.observed a) :
    ∀ a ∈ events.flatMap Discv5.Reseed.RISCV64.nativeCopyObservation, a.Within layout.observed := by
  intro a listed
  have granted := Discv5.Reseed.RISCV64.copyObservation_safe entry ran a listed
  cases a with
  | fetch pc width =>
    intro i fit
    exact code _ (granted.1 i fit)
  | read addr width =>
    obtain ⟨rfl, hit, _⟩ := granted
    intro i fit
    have zero : i = 0 := by change i < 1 at fit; omega
    simpa [zero] using source addr hit
  | write addr width =>
    obtain ⟨rfl, hit, _⟩ := granted
    intro i fit
    have zero : i = 0 := by change i < 1 at fit; omega
    simpa [zero] using target addr hit

end Discv5.IDVerify.RISCV64
