import Proofs.Discv5ShellReceiveRISCV64LinuxPeer

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)

set_option linter.unusedSimpArgs false

def EventBacking (place : Placement) (owner : Machine) (p : Address) : Prop :=
  ∃ v, (eventStorage owner).Contains v ∧ place.backing v = p

def SameRAM (hidden : Address → Prop) (m n : RAM) : Prop :=
  ∀ p, ¬hidden p → m[p.toNat]? = n[p.toNat]?

def PublicView (hidden : Address → Prop) (s t : Machine) : Prop :=
  {s with mem := ∅} = {t with mem := ∅} ∧ SameRAM hidden s.mem t.mem

theorem PublicView.replace {hidden : Address → Prop} {s t : Machine}
    (same : PublicView hidden s t) : {s with mem := t.mem} = t := by
  exact congrArg (fun r : Machine => {r with mem := t.mem}) same.1

theorem PublicView.put {hidden : Address → Prop} {s t : Machine} (pair : PublicView hidden s t)
    (reg : Register) (value : RegisterType reg) :
    PublicView hidden (Discv5.RISCV64.LinuxRAM.put s reg value) (Discv5.RISCV64.LinuxRAM.put t reg value) := by
  exact ⟨congrArg (fun u => Discv5.RISCV64.LinuxRAM.put u reg value) pair.1, pair.2⟩

theorem PublicView.gpr {hidden : Address → Prop} {s t : Machine} (pair : PublicView hidden s t)
    (reg : GPR) (value : Address) : PublicView hidden (reg.write s value) (reg.write t value) := by
  have same := congrArg (fun u => reg.write u value) pair.1
  cases reg <;> exact ⟨same, pair.2⟩

theorem SameRAM.refl (hidden : Address → Prop) (m : RAM) : SameRAM hidden m m := fun _ _ => rfl

theorem SameRAM.symm {hidden : Address → Prop} {m n : RAM} (same : SameRAM hidden m n) :
    SameRAM hidden n m := fun p visible => (same p visible).symm

theorem SameRAM.trans {hidden : Address → Prop} {m n z : RAM} (first : SameRAM hidden m n)
    (second : SameRAM hidden n z) : SameRAM hidden m z := fun p visible => (first p visible).trans (second p visible)

theorem SameRAM.store {hidden : Address → Prop} {m n : RAM} (same : SameRAM hidden m n)
    (p : Address) (b : BitVec 8) :
    SameRAM hidden (m.insert p.toNat b) (n.insert p.toNat b) := by
  intro q visible
  simp only [Std.ExtHashMap.getElem?_insert, same q visible]

theorem SameRAM.hide {hidden : Address → Prop} (m : RAM) {p : Address} (secret : hidden p) (b : BitVec 8) :
    SameRAM hidden (m.insert p.toNat b) m := by
  intro q visible
  have away : p.toNat ≠ q.toNat := fun eq => visible (BitVec.eq_of_toNat_eq eq ▸ secret)
  simp [Std.ExtHashMap.getElem?_insert, away]

theorem SameRAM.fold {hidden : Address → Prop} {α : Type} (items : List α)
    (physical : α → Address) (value : α → BitVec 8) {m n : RAM} (same : SameRAM hidden m n) :
    SameRAM hidden (items.foldl (fun mem i => mem.insert (physical i).toNat (value i)) m)
      (items.foldl (fun mem i => mem.insert (physical i).toNat (value i)) n) := by
  induction items generalizing m n with
  | nil => exact same
  | cons i tail ih => exact ih (same.store _ _)

theorem SameRAM.hideFold {hidden : Address → Prop} {α : Type} (items : List α)
    (physical : α → Address) (value : α → BitVec 8) (m : RAM) (allowed : ∀ i ∈ items, hidden (physical i)) :
    SameRAM hidden (items.foldl (fun mem i => mem.insert (physical i).toNat (value i)) m) m := by
  induction items generalizing m with
  | nil => exact .refl _ _
  | cons item tail ih =>
    exact (ih _ (fun i member => allowed i (List.mem_cons_of_mem _ member))).trans
      (.hide _ (allowed item (List.mem_cons_self ..)) _)

theorem EventBacking.writable {place : Placement} {owner : Machine} {p : Address}
    (secret : EventBacking place owner p) : WritableBacking place owner p := by
  obtain ⟨v, inside, alias⟩ := secret
  exact ⟨v, ⟨eventStorage owner, by simp [writableRegions], inside⟩, alias⟩

theorem protectedVisible {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {owner : Machine} {v : Address}
    (entry : Entry place table socket deadline owner) (inStable : inRegions (stableRegions owner) v) :
    ¬EventBacking place owner (place.backing v) := fun hidden =>
  entry.stableAliases v inStable hidden.writable

theorem readVisible {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {owner : Machine} {v : Address}
    (entry : Entry place table socket deadline owner) (inside : inRegions (readableRegions owner) v) :
    ¬EventBacking place owner (place.backing v) := by
  intro hidden
  obtain ⟨region, list, point⟩ := inside
  simp only [readableRegions, List.mem_cons, List.not_mem_nil, or_false] at list
  rcases list with rfl | rfl | rfl
  · obtain ⟨secret, within, alias⟩ := hidden
    have different : v ≠ secret := fun eq => entry.distinctScratch v point (eq.symm ▸ within)
    exact entry.scratchAliases v secret ⟨frame owner, by simp [writableRegions], point⟩
      ⟨eventStorage owner, by simp [writableRegions], within⟩ different alias.symm
  · exact protectedVisible entry ⟨_, by simp [stableRegions], point⟩ hidden
  · exact protectedVisible entry ⟨_, by simp [stableRegions], point⟩ hidden

theorem PublicView.bytes {hidden : Address → Prop} {place : Placement} {s t : Machine}
    (same : PublicView hidden s t) (ptr : Address) (n : Nat)
    (visible : ∀ j < n, ¬hidden (place.backing (ptr + BitVec.ofNat 64 j))) :
    mappedBytes (memoryView place s) ptr n = mappedBytes (memoryView place t) ptr n := by
  apply Discv5.ShellSend.RISCV64.Linux.bytesViewSame
  intro i hi
  exact congrArg (fun v => v.getD 0) (same.2 _ (visible i hi))

theorem PublicView.readGpr {hidden : Address → Prop} {s t : Machine} (same : PublicView hidden s t)
    (reg : regidx) : readGPR s reg = readGPR t reg := by
  rw [← same.replace]
  exact (readGPR_setMemory _ _ _).symm

theorem PublicView.known {hidden : Address → Prop} {s t : Machine} {rf : Registers}
    (same : PublicView hidden s t) (known : agrees s rf) : agrees t rf := by
  rw [← same.replace]
  intro reg
  have h := known reg
  cases reg <;> exact h

theorem Entry.onPublicRAM {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {owner : Machine} (entry : Entry place table socket deadline owner)
    (ram : RAM) (same : SameRAM (EventBacking place owner) owner.mem ram) :
    Entry place table socket deadline {owner with mem := ram} := by
  have native (current : Machine) (stable : RuntimeStable place {owner with mem := ram} current) :
      RuntimeStable place owner current := by
    refine ⟨stable.1, stable.2.1, ?_⟩
    intro p metadata
    have shown : ¬EventBacking place owner p := by
      rintro ⟨v, within, alias⟩
      exact metadata (alias ▸ entry.ordinaryBacking v ⟨eventStorage owner, by simp [writableRegions], within⟩)
    exact (stable.2.2 p metadata).trans (same p shown).symm
  have mapped : ∀ ptr n, (∀ j < n, ¬EventBacking place owner (place.backing (ptr + BitVec.ofNat 64 j))) →
      mappedBytes (memoryView place {owner with mem := ram}) ptr n = mappedBytes (memoryView place owner) ptr n :=
    fun ptr n visible => (PublicView.bytes (show PublicView _ owner {owner with mem := ram} from ⟨rfl, same⟩)
      ptr n visible).symm
  refine {entry with
    generalRegisters := ?_
    extensions := fun s stable => entry.extensions s (native s stable)
    callerImage := ?_
    clockImage := ?_
    endpointImage := ?_
    dataProfile := fun s stable => entry.dataProfile s (native s stable)
    dataUnmasked := fun s stable => entry.dataUnmasked s (native s stable)
    fetchRAM := fun s stable => entry.fetchRAM s (native s stable)
    loadRAM := fun s stable => entry.loadRAM s (native s stable)
    storeRAM := fun s stable => entry.storeRAM s (native s stable)
    storedSocket := ?_
    storedDeadline := ?_}
  · intro reg
    obtain ⟨value, read⟩ := entry.generalRegisters reg
    exact ⟨value, rX_setMemory read ram⟩
  · intro i hi
    have good := offset_in_region (entry.valid (code owner) (by simp [stableRegions, executableRegions]))
      (Nat.lt_of_lt_of_le hi (show image.length ≤ executableExtent from by decide +kernel))
    have visible := protectedVisible entry ⟨code owner, by simp [stableRegions, executableRegions], good⟩
    change ram[(place.backing (pc owner + BitVec.ofNat 64 i)).toNat]?.getD 0 = _
    rw [← same (place.backing (pc owner + BitVec.ofNat 64 i)) visible]
    exact entry.callerImage i hi
  · dsimp only
    intro i hi
    have good := offset_in_region (entry.valid (clockCode owner) (by simp [stableRegions, executableRegions]))
      (Nat.lt_of_lt_of_le hi (show Discv5.ShellNow.LinuxRISCV64.imageBytes.length ≤ 52 from by decide +kernel))
    have visible := protectedVisible entry ⟨clockCode owner, by simp [stableRegions, executableRegions], good⟩
    change ram[(place.backing (clockBase (pc owner) + BitVec.ofNat 64 i)).toNat]?.getD 0 = _
    rw [← same (place.backing (clockBase (pc owner) + BitVec.ofNat 64 i)) visible]
    exact entry.clockImage i hi
  · dsimp only
    intro i hi
    have good := offset_in_region (entry.valid (endpointCode owner) (by simp [stableRegions, executableRegions]))
      (Nat.lt_of_lt_of_le hi (show Discv5.ShellEndpoint.LinuxRISCV64.imageBytes.length ≤ 140 from by decide +kernel))
    have visible := protectedVisible entry ⟨endpointCode owner, by simp [stableRegions, executableRegions], good⟩
    change ram[(place.backing (endpointBase (pc owner) + BitVec.ofNat 64 i)).toNat]?.getD 0 = _
    rw [← same (place.backing (endpointBase (pc owner) + BitVec.ofNat 64 i)) visible]
    exact entry.endpointImage i hi
  · change mappedBytes (memoryView place {owner with mem := ram}) (context owner).base 8 = _
    rw [mapped]
    · exact entry.storedSocket
    intro i fits
    exact protectedVisible entry ⟨context owner, by simp [stableRegions],
      offset_in_region (entry.valid _ (by simp [stableRegions])) (show i < 64 by omega)⟩
  · change mappedBytes (memoryView place {owner with mem := ram}) (deadlineWord owner).base 8 = _
    rw [mapped]
    · exact entry.storedDeadline
    intro i fits
    exact protectedVisible entry ⟨deadlineWord owner, by simp [stableRegions],
      offset_in_region (entry.valid _ (by simp [stableRegions])) fits⟩

theorem PublicView.frame {place : Placement} {owner s : Machine}
    (kept : Kept place owner owner s) (ram live : RAM)
    (original : SameRAM (EventBacking place owner) owner.mem ram)
    (current : SameRAM (EventBacking place owner) s.mem live) :
    Kept place {owner with mem := ram} {owner with mem := ram} {s with mem := live} := by
  refine {kept with memory := ?_}
  intro p away
  have exposed : ¬EventBacking place owner p := fun h => away h.writable
  exact (current p exposed).symm.trans ((kept.memory p away).trans (original p exposed))

/-- The return status, sender sockaddr, and sender length are part of the
public OS exchange. Datagram payload bytes are private event data. -/
structure ReceivePublic (a b : ReceiveCompletion) : Prop where
  result : rawReceive a = rawReceive b
  sender : a.senderBytes = b.senderBytes
  length : a.senderLength = b.senderLength

inductive PublicInputs : List NativeInput → List NativeInput → Prop
  | done : PublicInputs [] []
  | clock {xs ys} (c : Discv5.ShellNow.LinuxRISCV64.ClockCompletion) (rest : PublicInputs xs ys) :
      PublicInputs (.clock c :: xs) (.clock c :: ys)
  | poll {xs ys} (c : PollCompletion) (rest : PublicInputs xs ys) :
      PublicInputs (.poll c :: xs) (.poll c :: ys)
  | receive {xs ys} {c d : ReceiveCompletion} (same : ReceivePublic c d) (rest : PublicInputs xs ys) :
      PublicInputs (.receive c :: xs) (.receive d :: ys)

def PublicEdge (place : Placement) (owner s t : Machine) (trace : List Observation)
    (effects : List Effect) : Prop :=
  ∀ (ram live : RAM) (other : List NativeInput),
    SameRAM (EventBacking place owner) owner.mem ram → SameRAM (EventBacking place owner) s.mem live →
    PublicInputs (effects.map Effect.input) other →
    ∃ final actual, Replay place {owner with mem := ram} {s with mem := live} trace actual final ∧
      actual.map Effect.input = other ∧ PublicView (EventBacking place owner) t final

end Discv5.ShellReceive.RISCV64.Linux
