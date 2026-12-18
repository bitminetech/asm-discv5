import ImportedProofs.Discv5HandleMessage.RISCV64RequestStep

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


variable {initial : Machine}
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.RISCV64 (fixedRegs)
open Discv5.Bucket.RISCV64 (pushState)
variable {code : Word → Prop} {t : Machine}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort hiding Machine
open Discv5.Reseed.RISCV64
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : Machine}
open Rlp.Reference (Record itemAt)
variable {c : Driver p base l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}


def handoffParts (base : Address) (initial : Machine) (l : Layout) (offset : Nat)
    (body : ByteArray) (outcome : Decision) (h : Handler) :=
  preRoute base initial l offset body outcome ++ [.native (toHandler base (some h))]

structure DispatchHost (c : Driver p base l code d b initial) (offset : Nat) (tag : UInt8)
    (body : ByteArray) (outcome : Decision) : Prop where
  request : RequestHost c offset tag body outcome
  arch : l.isa = .riscv64
  reply : l.origin = .reply
  region : ∀ s, Reaches c (preRoute base initial l offset body outcome) s → RegionReady p s base (link initial)
  destination : ∀ h, outcome.dispatch = some h → Sail.BitVec.access (childPC base (callee h)) 0 = 0#1
  room : ∀ h, outcome.dispatch = some h →
    (childLayout l (c.child h)).Valid d ∧ FrameAt (frame (childLayout l (c.child h)) h) (stack initial).base
  source : ∀ id xs h, outcome = .identified id xs (some h) →
    Needs (childLayout l (c.child h)) (ramView p initial) d b id xs h
  loader : ∀ id xs h t, outcome = .identified id xs (some h) →
    Reaches c (handoffParts base initial l offset body outcome h) t →
    ∃ r, OnNodes.Views r (ramView p initial) ∧
      Mapping p (childPC base (callee h)) (childLayout l (c.child h)) (ramView p initial) d b id xs code t r h (c.select id xs h t)

def Waiting (c : Driver p base l code d b initial) (offset : Nat) (body : ByteArray)
    (outcome : Decision) (t : Machine) :=
  (certified c (headParts base initial l offset body outcome ++ fieldParts base l body outcome) t ∧
    Restorable p base code initial t ∧ Retained l (ramView p initial) (ramView p t) ∧
    outcome.dispatch = none ∧
    (∀ id xs, outcome = .identified id xs none → Stored l (ramView p t) body id xs)) ∨
  (∃ id xs h, outcome = .identified id xs (some h) ∧
    certified c (handoffParts base initial l offset body outcome h) t ∧
    Offered p base l code initial t h (c.child h) d b body id xs ∧ (selectedService c id xs h t).entry)

theorem dispatch_prefix (o : Origin p base l code d initial plaintext offset)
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
  have region := env.region s before.reaches
  cases pick : handler tag with
  | none =>
    rw [pick] at found
    obtain ⟨t,path,same,post,done⟩ :=
      frame.noHandler region pc label pick
    have next := before.extend (Block.native path)
    refine ⟨t,.inl ⟨?_,done,post.data,by rw [found]; rfl,?_⟩⟩
    · rw [found] at next ⊢
      exact next
    · intro id' xs' eq
      have identity := found.symm.trans eq
      cases identity
      simp only [ramView,view,same]
      exact stored
  | some h =>
    rw [pick] at found
    have hit : outcome.dispatch = some h := by rw [found]; rfl
    obtain ⟨v,space⟩ := env.room h hit
    have source := env.source id xs h found
    obtain ⟨go,prepared⟩ :=
      offer frame region pc label pick stored v env.reply source (env.destination h hit)
    have next := before.extend (Block.native go)
    obtain ⟨r,views,mapping⟩ := env.loader id xs h _ found next.reaches
    have entry := prepared.entry env.arch space views source mapping
    exact ⟨_,.inr ⟨id,xs,h,found,next,prepared,entry⟩⟩

end Discv5.HandleMessage.RISCV64
