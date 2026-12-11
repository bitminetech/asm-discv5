import ImportedProofs.Discv5MessageDecrypt.X86_64.Native
import ImportedProofs.Discv5MessageDecrypt.Reference

namespace Discv5.MessageDecrypt.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule)
open Crypto.AES128GCMAE.X86_64 (wrapperOutputCapacity)
open Crypto.Reference (AES128Key gcmAD)

local notation "GCM" => Crypto.AES128GCMAD.X86_64.family
local notation "GcmCall" => Crypto.AES128GCMAD.X86_64.Invocation
local notation "GcmResult" => Crypto.AES128GCMAD.X86_64.Result

def noPeer (scope : BorrowScope) : Environment scope where
  memory _ s := s.mem
  event _ _ := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  keeps _ _ _ _ := rfl
  permitted _ _ := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

private theorem serial_of_identity {Image : Type} {family : Family Image}
    {authority : Authority} {scope : BorrowScope} {s out : Cpu} {events : List Event} {tick : Nat}
    (scheduled : LinkedSchedule family authority (noPeer scope) tick s events out) :
    LinkedReplay family authority s events out := by
  induction scheduled with
  | nil => exact .nil _
  | @step tick before after routine inst events data live fetched form observes rights _ replay =>
    have memEq : {before with mem := (noPeer scope).memory tick before} = before := by
      cases before
      rfl
    rw [memEq] at fetched replay
    exact .step live fetched form observes rights replay

structure OpenEntry (base : Val) (cpu : Cpu) (packet : ByteArray) (header : Header)
    (key : AES128Key) (capacity : Nat) where
  invocation : GcmCall base
  stateAgreement : invocation.cpu = cpu
  keyAgreement : invocation.key = key
  nonceAgreement : invocation.iv = header.nonce
  sealedAgreement : invocation.sealed = sealedList packet header
  associatedAgreement : invocation.associated = associatedList header
  extentAgreement : invocation.outputExtent = capacity
  capacityAgreement : (wrapperOutputCapacity cpu).toNat = capacity

theorem OpenEntry.reference {base : Val} {cpu : Cpu} {packet : ByteArray} {header : Header}
    {key : AES128Key} {capacity : Nat} (entry : OpenEntry base cpu packet header key capacity) :
    entry.invocation.reference = gcmAD key header.nonce (sealedList packet header) (associatedList header) capacity := by
  rw [Crypto.AES128GCMAD.X86_64.Invocation.reference, entry.keyAgreement, entry.nonceAgreement,
    entry.sealedAgreement, entry.associatedAgreement, entry.stateAgreement, entry.capacityAgreement]

theorem open_native {base child : Val} {copyWord gcmWord : UInt32}
    {cpu : Cpu} {packet : ByteArray} {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : OpenEntry child cpu packet header key capacity) :
    ∃ out events, LinkedReplay (family base child copyWord gcmWord) entry.invocation.authority cpu events out ∧
      events.length ≤ Crypto.AES128GCMAD.X86_64.budget entry.invocation ∧
      GcmResult entry.invocation out ∧
      ∀ e ∈ events, CallAccess entry.invocation.scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  have complete : Crypto.AES128GCMAD.X86_64.specification.Complete :=
    Crypto.AES128GCMAD.X86_64.aes128_gcm_ad.equal.referenceAndSafety
  let env := noPeer entry.invocation.scope
  obtain ⟨out, events, ran, budget, result, grants⟩ := complete entry.invocation env
  change LinkedSchedule (GCM child) entry.invocation.authority env 0 entry.invocation.cpu events out at ran
  have replay := lift_open (base := base) (copy := copyWord) (gcm := gcmWord) (serial_of_identity ran)
  rw [entry.stateAgreement] at replay
  refine ⟨out, events, replay, budget, result, ?_⟩
  intro e occurs
  exact grants e occurs _ (List.mem_singleton_self _)

theorem open_native_parent {base child : Val} {copyWord gcmWord : UInt32} {authority : Authority}
    {cpu : Cpu} {packet : ByteArray} {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : OpenEntry child cpu packet header key capacity)
    (masked : entry.invocation.authority =
      Crypto.AES128GCMAD.X86_64.childAuthority authority entry.invocation.scope) :
    ∃ out events, LinkedReplay (family base child copyWord gcmWord) authority cpu events out ∧
      events.length ≤ Crypto.AES128GCMAD.X86_64.budget entry.invocation ∧
      GcmResult entry.invocation out ∧
      (∀ p, ¬entry.invocation.scope.exclusive p → out.mem.read p = cpu.mem.read p) := by
  let env := noPeer entry.invocation.scope
  obtain ⟨out, events, ran, budget, result, _⟩ :=
    Crypto.AES128GCMAD.X86_64.aes128_gcm_ad.equal.referenceAndSafety entry.invocation env
  change LinkedSchedule (GCM child) entry.invocation.authority env 0 entry.invocation.cpu events out at ran
  have replay := serial_of_identity ran
  have frame (p : Val) (outside : ¬entry.invocation.scope.exclusive p) :
      out.mem.read p = cpu.mem.read p := by
    rw [← entry.stateAgreement]
    exact replay.keeps_unwritable p (fun writes => outside ((masked ▸ writes).2))
  rw [masked, entry.stateAgreement] at replay
  exact ⟨out, events, lift_open (Crypto.AES128GCMAD.X86_64.path_of_child replay), budget, result, frame⟩

theorem open_native_pair {base child : Val} {copyWord gcmWord : UInt32}
    {first second : Cpu} {packetA packetB : ByteArray} {headerA headerB : Header}
    {keyA keyB : AES128Key} {capacityA capacityB : Nat}
    (a : OpenEntry child first packetA headerA keyA capacityA)
    (b : OpenEntry child second packetB headerB keyB capacityB)
    (same : Crypto.AES128GCMAD.X86_64.SamePublic a.invocation b.invocation) :
    ∃ outA outB events,
      LinkedReplay (family base child copyWord gcmWord) a.invocation.authority first events outA ∧
      LinkedReplay (family base child copyWord gcmWord) b.invocation.authority second events outB := by
  let envA := noPeer a.invocation.scope
  let envB := noPeer b.invocation.scope
  have paired : ∃ outA outB events,
      LinkedSchedule (GCM child) a.invocation.authority envA 0 a.invocation.cpu events outA ∧
      LinkedSchedule (GCM child) b.invocation.authority envB 0 b.invocation.cpu events outB :=
    Crypto.AES128GCMAD.X86_64.aes128_gcm_ad.equal.publicControlAndAddresses a.invocation b.invocation envA envB same
  obtain ⟨outA, outB, events, runA, runB⟩ := paired
  have serialA := lift_open (base := base) (copy := copyWord) (gcm := gcmWord) (serial_of_identity runA)
  have serialB := lift_open (base := base) (copy := copyWord) (gcm := gcmWord) (serial_of_identity runB)
  rw [a.stateAgreement] at serialA
  rw [b.stateAgreement] at serialB
  exact ⟨outA, outB, events, serialA, serialB⟩

end Discv5.MessageDecrypt.X86_64
