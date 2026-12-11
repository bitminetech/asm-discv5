import Proofs.Discv5ShellSendRISCV64LinuxStep

namespace Discv5.ShellSend.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (pc)

def FetchAuthority (place : Placement) (initial : Machine) (fetches : List (Address × Nat)) : Prop :=
  ∀ f ∈ fetches, ∀ i < f.2,
    Executable initial (f.1 + BitVec.ofNat 64 i) ∧ place.mapping.executable (f.1 + BitVec.ofNat 64 i)

def ReadAuthority (place : Placement) (initial : Machine) (action : Action)
    (read : Option (Address × Nat)) : Prop :=
  ∀ a w, read = some (a, w) → (w = 4 ∨ w = 8) ∧ a.toNat % w = 0 ∧
    ∀ i < w, Readable initial action (a + BitVec.ofNat 64 i) ∧ place.mapping.readable (a + BitVec.ofNat 64 i)

def WriteAuthority (place : Placement) (initial : Machine) (write : Option (Address × Nat)) : Prop :=
  ∀ a w, write = some (a, w) → (w = 2 ∨ w = 4 ∨ w = 8) ∧ a.toNat % w = 0 ∧
    ∀ i < w, Writable initial (a + BitVec.ofNat 64 i) ∧ place.writable (a + BitVec.ofNat 64 i)

def SendAuthority (place : Placement) (initial : Machine) (action : Action) (call : Call) : Prop :=
  call.number = 206#64 ∧ call.flags = 0#64 ∧
  Span (actionStorage initial action) call.payload call.payloadLength.toNat ∧
  (∀ i < call.payloadLength.toNat, place.mapping.readable (call.payload + BitVec.ofNat 64 i)) ∧
  Span (frame initial) call.destination call.destinationLength.toNat ∧
  (∀ i < call.destinationLength.toNat, place.mapping.readable (call.destination + BitVec.ofNat 64 i))

def Granted (place : Placement) (initial : Machine) (action : Action) : Observation → Prop
  | .native _ fetch read write => FetchAuthority place initial fetch ∧
    ReadAuthority place initial action read ∧ WriteAuthority place initial write
  | .sockaddr obs => FetchAuthority place initial obs.fetches ∧
    ReadAuthority place initial action obs.read ∧ WriteAuthority place initial obs.write
  | .send _ fetch call => FetchAuthority place initial fetch ∧ SendAuthority place initial action call

theorem parentFetchAuthority {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial : Machine} (entry : Entry place table socket action initial)
    {site : Site} (listed : site ∈ sites) :
    FetchAuthority place initial (granulesAt (pc initial + BitVec.ofNat 64 site.offset) site.encoding) := by
  intro f seen i bound
  have valid := entry.valid (code (pc initial)) (by simp [immutable])
  have span := covered_granules valid entry.codeAlignment (siteGeometry listed) seen
  exact ⟨.inl (span i bound), entry.exec _ (.inl (span i bound))⟩

theorem readNative {s : Machine} {rf : Registers} (known : agrees s rf) (g : GPR) :
    readGPR s (r g.number) = rf g := by
  simp only [readGPR, GPR.runRead _ _ _ (known g)]

theorem nativeData (s : Machine) (rf : Registers) (known : agrees s rf) (op : Local) :
    dataAccesses op.lower s =
      ((op.readAddress rf).map (·, 8), (op.writeAddress rf).map (·, 8)) := by
  cases op with
  | load64 dst src imm =>
    change (some (readGPR s (r src.number) + imm.signExtend 64, 8), none) =
      (some (rf src + imm.signExtend 64, 8), none)
    rw [readNative known src]
  | store64 src dst imm =>
    change (none, some (readGPR s (r dst.number) + imm.signExtend 64, 8)) =
      (none, some (rf dst + imm.signExtend 64, 8))
    rw [readNative known dst]
  | equal _ _ sense _ => cases sense <;> rfl
  | _ => rfl

private theorem dataAuthority {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial step : Machine} {rf : Registers} (entry : Entry place table socket action initial)
    (known : agrees step rf) (op : Local)
    (load : LoadGranted initial action (op.readAddress rf))
    (store : StoreGranted initial (op.writeAddress rf)) :
    ReadAuthority place initial action (dataAccesses op.lower step).1 ∧
    WriteAuthority place initial (dataAccesses op.lower step).2 := by
  cases op with
  | load64 dst src imm =>
    have granted := load _ rfl
    refine ⟨?_, (fun _ _ h => by cases h)⟩
    intro a w h
    change some (readGPR step (r src.number) + imm.signExtend 64, 8) = some (a, w) at h
    rw [readNative known src] at h
    cases Option.some.inj h
    exact ⟨.inr rfl, granted.1, fun i fits => ⟨granted.2 i fits, entry.read _ (granted.2 i fits)⟩⟩
  | store64 src dst imm =>
    have granted := store _ rfl
    refine ⟨(fun _ _ h => by cases h), ?_⟩
    intro a w h
    change some (readGPR step (r dst.number) + imm.signExtend 64, 8) = some (a, w) at h
    rw [readNative known dst] at h
    cases Option.some.inj h
    exact ⟨.inr (.inr rfl), granted.1, fun i fits => ⟨granted.2 i fits, entry.write _ (granted.2 i fits)⟩⟩
  | equal lhs rhs sense imm => cases sense <;> exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  | _ => exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩

theorem nativeGranted {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial step : Machine} {rf : Registers} (entry : Entry place table socket action initial)
    (slot : Slot) (ordinary : slot ≠ 33) (known : agrees step rf)
    (load : LoadGranted initial action ((operation slot).readAddress rf))
    (store : StoreGranted initial ((operation slot).writeAddress rf)) :
    Granted place initial action (observe (pc initial) (siteAt slot) step) := by
  unfold observe
  rw [if_neg (nativeOffset ordinary)]
  have accesses := dataAuthority entry known (operation slot) load store
  rw [operationPinned] at accesses
  exact ⟨parentFetchAuthority entry (slotListed slot), accesses⟩

end Discv5.ShellSend.RISCV64.Linux
