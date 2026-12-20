import ImportedProofs.Secp256k1Sign.RecordChangeCanonicalX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Crypto.Baseline (AccessEvent)
variable {parent : Address} {s : Cpu}

open Crypto.Poly1305.X86_64 (move move_effect)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)

variable {t w : Cpu} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry} {g : EntrySet.X86_64.Grants}



variable {u z v : Cpu} {more also : Address → Prop}
    {a b : NestedBuild l base (Change.next x req.writes)}

variable {buffer : Address}

open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Discv5.EmitRecord.X86_64 (LocalWrite actionBytes usedWord stateAddress)

variable {actual : Nat} {key : Fn} {stack : Address → Prop} {g : EmitRecord.X86_64.Grants}

open Discv5.Copy.X86_64 (Observation)
open Discv5.EmitRecord.X86_64 (Transcript)

variable {alt : Fn}

open Crypto.Baseline (BorrowScope)
variable {c : Copy.X86_64.Grants}

variable {other : Vector UInt8 32} {k : Copy.X86_64.Grants}


open Crypto.HMACSHA256.X86_64 (frame_saved_outside frame_saved_memory pushedMemory)

theorem Installed.same {exec : Address → Prop} (h : Installed exec parent s) (eq : t.mem = s.mem) :
    Installed exec parent t := by
  refine ⟨h.fit,?_,?_⟩
  · rw [eq];exact h.loaded
  · exact h.executable

variable (p : Ticket l base c g s x req sk key live keep buffer actual capacity used)

theorem Ticket.opening :
    Installed p.provision.exec s.rip (execute prepare s) := by
  have h := p.provision.installed
  have op := p.op
  have eq := (open_frame s op.save.live).memory
  refine h.retained ?_ p.provision.text
  rw [eq,← frame_saved_memory .entry]
  exact fun q hq => frame_saved_outside .entry s _ (op.stack q hq).1

theorem Updated.loaded {snapshot tr}
    (assets : SetterAssets c s x req sk live keep)
    (h : Updated c s t w x sk snapshot req tr) :
    Installed p.provision.exec s.rip t ∧ Installed p.provision.exec s.rip w ∧
    Installed p.provision.exec s.rip (afterSetter req.endpoint w) ∧
    (∀ edge ∈ prefixBlocks req.endpoint, Installed p.provision.exec s.rip (prefixState s t w req.endpoint edge)) := by
  have text : covers keep s.rip bytes.length :=
    fun j hj => p.fallback.retained _ (p.provision.text j hj)
  have start : Saved s t snapshot := by
    cases h with
    | entry run _ => exact run.save
    | endpoint _ run _ => exact run.save
  obtain ⟨first,prior⟩ := p.op.start start
  have saved : Installed p.provision.exec s.rip t :=
    p.provision.installed.retained prior p.provision.text
  have frames : Retained keep t.mem.read w.mem.read ∧
      Started s t w x req sk ∧ (afterSetter req.endpoint w).mem = w.mem ∧
      canonical (s.rip + 72) = true ∧ SetterReturn s.rip req.endpoint t w := by
    have normal := p.fallback.normal
    cases h with
    | @entry e tr run _ =>
      change Recovery.EntryFallback c s x e sk live keep at assets
      have a := assets.openCall
      exact ⟨run.frame a p.fallback.push assets.apart,run.started a normal,
        (run.launch a normal p.fallback.target p.fallback.build).2.1,a.fall,run.returned⟩
    | @endpoint req tr kind run _ =>
      have loan : Recovery.EndpointFallback c s x req sk live keep := by
        cases req <;> first | exact assets | contradiction
      have a := loan.openCall
      have frame := run.frame a p.fallback.push loan.apart
      refine ⟨frame,run.started a normal,?_⟩
      rw [kind]
      exact ⟨(run.launch a normal p.fallback.target p.fallback.build).2.1,a.fall,run.returned⟩
  obtain ⟨stable,begun,mem,fall,back⟩ := frames
  have returned : Installed p.provision.exec s.rip w := saved.retained stable text
  refine ⟨saved,returned,returned.same mem,?_⟩
  obtain ⟨_,dispatchEq,active,_⟩ := dispatch_effect t s.rip first.pc first.regs.1 fall
  have selected : Installed p.provision.exec s.rip (execute selectEvent t) := saved.same dispatchEq
  intro edge hit
  cases ep : req.endpoint
  · rw [ep] at hit
    simp [prefixBlocks] at hit
    have m := (entry_args (execute selectEvent t) active).2.1
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p.provision.installed
    · exact p.opening
    · exact saved
    · exact selected
    · exact selected.same m
    · exact returned
  · rw [ep] at hit
    simp [prefixBlocks] at hit
    have m := (endpoint_args (execute selectEvent t) active).2.1
    have dest : canonical (w.rip + 26) = true := by
      rw [back.pc,ep];simp only [if_true,BitVec.add_assoc];exact p.fallback.normal
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p.provision.installed
    · exact p.opening
    · exact saved
    · exact selected
    · exact selected.same m
    · exact returned
    · apply returned.same
      change (step ⟨.jmp (.rel 24),2⟩ w).mem = w.mem
      rw [skip w back.live dest]

end Discv5.RecordChange.X86_64
