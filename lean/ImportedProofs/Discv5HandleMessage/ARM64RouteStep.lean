import ImportedProofs.Discv5HandleMessage.ARM64RequestStep

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open Discv5.Bucket.ARM64 (stack)
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)
variable {code : Word → Prop} {t : State}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : State}
open Rlp.Reference (Record itemAt)
variable {c : Driver l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}


def handoffParts (initial : State) (l : Layout) (offset : Nat)
    (body : ByteArray) (outcome : Decision) (h : Handler) :=
  preRoute initial l offset body outcome ++ [.native (toHandler initial (some h))]

structure DispatchHost (c : Driver l code d b initial) (offset : Nat) (tag : UInt8)
    (body : ByteArray) (outcome : Decision) : Prop where
  request : RequestHost c offset tag body outcome
  arch : l.isa = .arm64
  reply : l.origin = .reply
  room : ∀ h, outcome.dispatch = some h →
    (childLayout l (c.child h)).Valid d ∧ FrameAt (frame (childLayout l (c.child h)) h) (stack initial).base
  source : ∀ id xs h, outcome = .identified id xs (some h) →
    Needs (childLayout l (c.child h)) initial.mem d b id xs h
  loader : ∀ id xs h t, outcome = .identified id xs (some h) →
    Reaches c (handoffParts initial l offset body outcome h) t →
    ∃ r, OnNodes.Views r initial.mem ∧
      Mapping (childLayout l (c.child h)) initial.mem d b id xs code t r h (c.select id xs h t)

def Waiting (c : Driver l code d b initial) (offset : Nat) (body : ByteArray)
    (outcome : Decision) (t : State) :=
  (certified c (headParts initial l offset body outcome ++ fieldParts initial l body outcome) t ∧
    Restorable code initial t ∧ Retained l initial.mem t.mem ∧
    outcome.dispatch = none ∧
    (∀ id xs, outcome = .identified id xs none → Stored l t.mem body id xs)) ∨
  (∃ id xs h, outcome = .identified id xs (some h) ∧
    certified c (handoffParts initial l offset body outcome h) t ∧
    Offered l code initial t h (c.child h) d b body id xs ∧ (selectedService c id xs h t).entry)

theorem dispatch_prefix (o : Origin l code d initial plaintext offset)
    (size : RLPDecode.Site.admits .message body)
    (split : plaintext.data.toList = tag :: body.data.toList)
    (decision : inspect tag body = outcome)
    (env : DispatchHost c offset tag body outcome) :
    ∃ t, Waiting c offset body outcome t := by
  obtain ⟨s,frame,label,choice⟩ := request_prefix o size split decision env.request
  rcases choice with ⟨checked,restore,noId⟩ | ⟨before,pc,id,xs,found,stored⟩
  · refine ⟨s,.inl ⟨checked,restore,frame.data,?_,?_⟩⟩
    · cases outcome <;> first | rfl | contradiction
    · intro id xs eq
      rw [eq] at noId
      contradiction
  cases pick : handler tag with
  | none =>
    rw [pick] at found
    obtain ⟨t,path,same,post,done⟩ :=
      frame.noHandler o pc label pick
    have next := before.extend (Block.native path)
    refine ⟨t,.inl ⟨?_,done,post.data,by rw [found]; rfl,?_⟩⟩
    · rw [found] at next ⊢
      exact next
    · intro id' xs' eq
      have identity := found.symm.trans eq
      cases identity
      rw [same]
      exact stored
  | some h =>
    rw [pick] at found
    have hit : outcome.dispatch = some h := by rw [found]; rfl
    obtain ⟨v,space⟩ := env.room h hit
    have source := env.source id xs h found
    obtain ⟨go,prepared⟩ :=
      offer frame o pc label pick stored v env.reply source
    have next := before.extend (Block.native go)
    obtain ⟨r,views,mapping⟩ := env.loader id xs h _ found next.reaches
    have entry := prepared.entry env.arch space views source mapping
    exact ⟨_,.inr ⟨id,xs,h,found,next,prepared,entry⟩⟩

end Discv5.HandleMessage.ARM64
