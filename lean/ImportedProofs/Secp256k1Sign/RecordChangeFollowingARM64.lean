import ImportedProofs.Secp256k1Sign.RecordChangeProgressiveARM64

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

open Discv5.IDVerify.ARM64 (move_effect)
open Crypto.X25519.Mul.ARM64 (mov)

variable {p : Ticket l base s x req sk key live keep buffer actual capacity used}

structure TextLoans (p : Ticket l base s x req sk key live keep buffer actual capacity used) : Prop where
  rejected : covers p.provision.backup s.pc bytes.length
  committed : covers p.provision.stack s.pc bytes.length

theorem Ticket.emit_loaded (p : Ticket l base s x req sk key live keep buffer actual capacity used)
    (text : TextLoans p) {y : State} {events}
    {pub : Publication actual (publishCall y)}
    (beforeCall : Installed s.pc t)
    (ret : Installed s.pc (checked (runDecoded RecordBuild.ARM64.leave y)))
    (pos : Positioned (addresses s) x req sk (checked (runDecoded RecordBuild.ARM64.leave y)) .emit)
    (prior : Retained p.provision.stack t.mem.read8 (publishCall y).mem.read8)
    (off : ∀ q, p.provision.stack q → untouched (publishCall y) q)
    (issued : Issued actual s (publishCall y) x req sk key buffer used pub)
    (done : pub.Done v events) :
    (∀ b ∈ publishBlocks, Loaded p (emitState (runDecoded RecordBuild.ARM64.leave y) v b) b) ∧
    Installed s.pc (skipRestore v) := by
  have kept := prior.trans (publish_retains pub done off)
  have perm := (_root_.ARM64.discv5_emit_record.equal.memorySafety _ _ _ _ pub.entry done.1).2.2.2.2
  have call := (enter_emit _ s.pc pos.pc).2.2.2.2.2
  have imageAt : Installed s.pc v := by
    refine ⟨ret.fit,ret.aligned,fun j hj => (kept _ (text.committed j hj)).trans
      (beforeCall.loaded j hj),?_⟩
    apply (allPerm_true_iff _ (·.x) _ _).mpr
    intro j hj
    rw [perm,publishCall,call]
    exact (allPerm_true_iff _ (·.x) _ _).mp ret.executable j hj
  refine ⟨?_,imageAt.same (issued.closing done).2.2.2⟩
  intro b hb
  simp [publishBlocks] at hb
  rcases hb with rfl | rfl | rfl
  · exact ret
  · apply ret.same
    change (runDecoded [mov .x0 .x28] _).mem = _
    rw [show Reg.x0 = Reg.gpr 0 from rfl,show Reg.x28 = Reg.gpr 28 from rfl,move_effect];rfl
  · exact imageAt

theorem SignedCompletion.loaded {f states snapshot tr tail}
    (text : TextLoans p) (beforeCall : Installed s.pc t)
    (inc : Installed s.pc (afterSetter req.endpoint w))
    (front : ∀ edge ∈ prefixBlocks req.endpoint, Installed s.pc (prefixState s t w req.endpoint edge))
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
    obtain ⟨_,failed,grant,_⟩ := entry.failed run r.fallback bad
    obtain ⟨restore,finish⟩ := p.restore_loaded text.rejected dec failed grant restored
    exact ⟨front,fun _ => p.sign_loaded inc installed sign,fun _ => check,fun _ => restore,
      fun no => (nomatch no),finish⟩
  | @publish v events pub ok issued done =>
    rw [ok] at valid ⊢
    have sign := valid.sign (by decide)
    have check := p.checked_loaded installed (sign .status (by simp [signingBlocks]))
    have regions : ∀ q, p.provision.assets.access q → reborrow a q := by
      unfold reborrow
      rw [sc]
      exact p.provision.regions _ entry.site
    obtain ⟨_,_,prior,_,off⟩ := entry.issue run p.provision.assets regions ok p.val
    obtain ⟨published,finish⟩ := p.emit_loaded text beforeCall check
      (valid.publish rfl .emit (by simp [publishBlocks])) prior off issued done
    exact ⟨front,fun _ => p.sign_loaded inc installed sign,fun no => (nomatch no),
      fun no => (nomatch no),fun _ => published,finish⟩

theorem Transaction.loaded {f states calls}
    (text : TextLoans p) (assets : SetterAssets s x req sk live keep)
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

end Discv5.RecordChange.ARM64
