import ImportedProofs.Secp256k1Sign.RecordChangeProgressiveX86_64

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


variable {p : Ticket l base c g s x req sk key live keep buffer actual capacity used}

structure TextLoans (p : Ticket l base c g s x req sk key live keep buffer actual capacity used) : Prop where
  rejected : covers p.provision.backup s.rip bytes.length
  committed : covers p.provision.stack s.rip bytes.length

theorem Ticket.emit_loaded (p : Ticket l base c g s x req sk key live keep buffer actual capacity used)
    (text : TextLoans p) {y : Cpu} {events}
    {pub : Publication g actual (publishCall y)}
    (beforeCall : Installed p.provision.exec s.rip t)
    (ret : Installed p.provision.exec s.rip (checked (execute RecordBuild.X86_64.leave y)))
    (pos : Positioned (addresses s) (checked (execute RecordBuild.X86_64.leave y)) .emit)
    (prior : Retained p.provision.stack t.mem.read (publishCall y).mem.read)
    (off : ∀ q, p.provision.stack q → untouched (publishCall y) q)
    (issued : Issued g actual s (publishCall y) x req sk key buffer used pub)
    (done : pub.Done v events) :
    (∀ b ∈ publishBlocks, Loaded p (emitState (execute RecordBuild.X86_64.leave y) v b) b) ∧
    Installed p.provision.exec s.rip (skipRestore v) := by
  have kept := prior.trans (publish_retains pub done off)
  have imageAt : Installed p.provision.exec s.rip v := beforeCall.retained kept text.committed
  refine ⟨?_,imageAt.same (issued.closing done p.provision.assets.back).2.2.2.2⟩
  intro b hb
  simp [publishBlocks] at hb
  rcases hb with rfl | rfl | rfl
  · exact ret
  · apply ret.same
    change (step (move .rdi .r15) _).mem = _
    rw [move_effect _ .rdi .r15 pos.access]
  · exact imageAt

theorem SignedCompletion.loaded {f states snapshot tr tail}
    (text : TextLoans p) (beforeCall : Installed p.provision.exec s.rip t)
    (inc : Installed p.provision.exec s.rip (afterSetter req.endpoint w))
    (front : ∀ edge ∈ prefixBlocks req.endpoint, Installed p.provision.exec s.rip (prefixState s t w req.endpoint edge))
    (h : SignedCompletion p t w f snapshot states tr tail) :
    states.Valid (Loaded p) req.endpoint (route x req sk) := by
  obtain ⟨receipt,a,sc,r,y,xs,secret,_,entry,run,installed,last⟩ := h
  subst sk
  have valid := receipt.valid
  cases last with
  | rollback bad restored =>
    rw [bad] at valid ⊢
    have sign := valid.sign (by decide)
    have check := p.checked_loaded installed (sign .status (by simp [signingBlocks]))
    have dec := p.adjusted false check (valid.undo rfl)
    obtain ⟨failed,grant,_⟩ := entry.failed run r.fallback r.assets.failPC bad
    obtain ⟨restore,finish⟩ := p.restore_loaded text.rejected dec failed grant restored
    exact ⟨front,fun _ => p.sign_loaded inc installed sign,fun _ => check,fun _ => restore,
      fun no => (nomatch no),finish⟩
  | @publish v events pub ok issued done =>
    rw [ok] at valid ⊢
    have sign := valid.sign (by decide)
    have check := p.checked_loaded installed (sign .status (by simp [signingBlocks]))
    obtain ⟨_,_,prior,off⟩ := entry.issue run p.provision.assets ok p.val
    obtain ⟨published,finish⟩ := p.emit_loaded text beforeCall check
      (valid.publish rfl .emit (by simp [publishBlocks])) prior off issued done
    exact ⟨front,fun _ => p.sign_loaded inc installed sign,fun no => (nomatch no),
      fun no => (nomatch no),fun _ => published,finish⟩

theorem Transaction.loaded {f states calls}
    (text : TextLoans p) (assets : SetterAssets c s x req sk live keep)
    (h : Transaction p f states calls) :
    states.Valid (Loaded p) req.endpoint (route x req sk) := by
  obtain ⟨_,t,w,start,rest⟩ := h
  obtain ⟨saved,_,afterCall,front⟩ := start.loaded p assets
  cases path : calls.signing with
  | some tr =>
    rw [path] at rest
    exact SignedCompletion.loaded text saved afterCall front rest
  | none =>
    rw [path] at rest
    obtain ⟨bad,eq,grant,_,_,run⟩ := rest
    obtain ⟨restore,finish⟩ := p.restore_loaded text.rejected afterCall (start.failed assets bad) grant run
    rw [eq,route,if_pos bad]
    exact ⟨front,fun no => (no rfl).elim,fun no => (nomatch no),fun _ => restore,
      fun no => (nomatch no),finish⟩

end Discv5.RecordChange.X86_64
