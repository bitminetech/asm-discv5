import ImportedProofs.Secp256k1Sign.RecordChangeChildrenARM64

namespace Discv5.RecordChange.ARM64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Crypto.Baseline (AccessEvent)
variable {parent : Address} {s : State}

open Crypto.HMACSHA256.ARM64 (writeWords_perm)

variable {t w : State} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry}



variable {u z v : State} {more also : Address → Prop}
    {a b : NestedBuild l base (Change.next x req.writes)}

variable {buffer : Address}

open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Discv5.EmitRecord.ARM64 (LocalWrite actionBytes usedWord stateAddress)

variable {actual : Nat} {key : Fn} {stack : Address → Prop}

open Discv5.Copy.ARM64 (Observation)
open Discv5.EmitRecord.ARM64 (Transcript)

variable {alt : Fn}

open Crypto.Baseline (BorrowScope)

variable {other : Vector UInt8 32}


open Crypto.HMACSHA256.ARM64 (writeWords_outside frameMem)

theorem Installed.same (h : Installed parent s) (eq : t.mem = s.mem) :
    Installed parent t := by
  refine ⟨h.fit,h.aligned,?_,?_⟩
  · rw [eq];exact h.loaded
  · rw [eq];exact h.executable

variable (p : Ticket l base s x req sk key live keep buffer actual capacity used)

include p

theorem Ticket.opening :
    Installed s.pc (runDecoded prepare s) := by
  have h := p.provision.installed
  have op := p.op
  have eq := (open_frame s op.save.frame op.save.header).memory
  refine h.retained ?_ ?_ p.provision.text
  · rw [eq];exact fun _ => writeWords_perm _ _ _ 12 _
  rw [eq]
  exact fun q hq => read8_of_cell _ (writeWords_outside _ _ _ 12 _ (op.stack q hq))

theorem Updated.loaded {snapshot tr}
    (assets : SetterAssets s x req sk live keep)
    (h : Updated s t w x sk snapshot req tr) :
    Installed s.pc t ∧ Installed s.pc w ∧
    Installed s.pc (afterSetter req.endpoint w) ∧
    (∀ edge ∈ prefixBlocks req.endpoint, Installed s.pc (prefixState s t w req.endpoint edge)) := by
  have text : covers keep s.pc bytes.length :=
    fun j hj => p.fallback.retained _ (p.provision.text j hj)
  have start : Saved s t snapshot := by
    cases h with
    | entry run _ => exact run.save
    | endpoint _ run _ => exact run.save
  obtain ⟨first,prior⟩ := p.op.start start
  have saved : Installed s.pc t :=
    p.provision.installed.retained prior.perm prior.bytes p.provision.text
  have frames : Resident keep t.mem w.mem ∧
      Started s t w x req sk ∧ (afterSetter req.endpoint w).mem = w.mem := by
    have code : ∀ q, (s.mem.perm q).x = true → keep q :=
      fun q hq => p.fallback.retained q (p.op.code q hq)
    cases h with
    | @entry e tr run _ =>
      change Recovery.EntryFallback s x e sk live keep at assets
      have a := assets.openCall
      exact ⟨run.frame a code assets.apart,run.started a,
        (run.launch a p.fallback.seq).2.1⟩
    | @endpoint req tr kind run _ =>
      have loan : Recovery.EndpointFallback s x req sk live keep := by
        cases req <;> first | exact assets | contradiction
      have a := loan.openCall
      have frame := run.frame a code loan.apart
      refine ⟨frame,run.started a,?_⟩
      rw [kind]
      exact (run.launch a p.fallback.seq).2.1
  obtain ⟨stable,begun,mem⟩ := frames
  have returned : Installed s.pc w := saved.retained stable.perm stable.bytes text
  refine ⟨saved,returned,returned.same mem,?_⟩
  have read := (begun.2 .select (by simp [prefixBlocks])).access
  have dispatchEq := (dispatch_effect t s.pc first.pc read).2.1
  have selected : Installed s.pc (dispatch t) := saved.same dispatchEq
  intro edge hit
  cases ep : req.endpoint
  · rw [ep] at hit
    simp [prefixBlocks] at hit
    have access := (begun.2 .entry (by simp [prefixBlocks,ep])).access
    have m := (entry_args (dispatch t) access.1 access.2).2.1
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p.provision.installed
    · exact p.opening
    · exact saved
    · exact selected
    · exact selected.same m
    · exact returned
  · rw [ep] at hit
    simp [prefixBlocks] at hit
    have m := (endpoint_args (dispatch t)).2.1
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p.provision.installed
    · exact p.opening
    · exact saved
    · exact selected
    · exact selected.same m
    · exact returned
    · exact returned.same rfl

end Discv5.RecordChange.ARM64
