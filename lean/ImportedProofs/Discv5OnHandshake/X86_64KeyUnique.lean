import ImportedProofs.Discv5OnHandshake.X86_64Handler

namespace Discv5.DeriveKeys.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Crypto.X86_64 (Environment Event)
open Discv5.Imported.Secp256k1ECDH.X86_64 (key_fetch_unique)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

variable {s t u v : Cpu} {layout : LinkLayout} {a g : Authority}
  {base : Val} {b : BorrowScope} {env : Environment b} {tick : Nat}

namespace ExpandTrace
open private routines_equal hmac_interval hmac_excludes_sha from Proofs.Discv5DeriveKeysX86_64ExpandPublic

theorem Flat.independent {e f : Event}
    (left : Flat base a s e u) (right : Flat base g s f v) : e = f ∧ u = v := by
  cases left with
  | body l =>
    cases l with
    | localStep kind fetched _ _ _ data _ =>
      cases right with
      | body k =>
        cases k with
        | localStep other observed _ _ _ access _ =>
          have eq := routines_equal kind other (hmac_interval kind fetched) (hmac_interval other observed)
          subst_vars
          cases Option.some.inj (fetched.symm.trans observed)
          cases Option.some.inj (data.symm.trans access)
          exact ⟨rfl, rfl⟩
      | sha observed _ _ => exact (hmac_excludes_sha kind fetched observed).elim
  | sha fetched stepped data =>
    cases right with
    | body k =>
      cases k with
      | localStep kind observed _ _ _ _ _ => exact (hmac_excludes_sha kind observed fetched).elim
    | sha observed next access =>
      cases Option.some.inj (fetched.symm.trans observed)
      cases Option.some.inj (stepped.symm.trans next)
      cases Option.some.inj (data.symm.trans access)
      exact ⟨rfl, rfl⟩

end ExpandTrace

variable {i j : Site} {e f : InstructionObservation}

theorem Retire.independent (l : Retire layout s a i t e u) (r : Retire layout s g j t f v) :
    e = f ∧ u = v := by
  cases Site.unique l.location r.location
  cases l with
  | outer _ left _ data =>
    cases r with
    | outer _ right _ more =>
      cases Option.some.inj (left.symm.trans right)
      cases Option.some.inj (data.symm.trans more)
      exact ⟨rfl, rfl⟩
  | key _ known left form data =>
    cases r with
    | key _ other right valid more =>
      obtain ⟨rfl, obs⟩ := key_fetch_unique known other form valid left right
      cases Option.some.inj (data.symm.trans (obs.trans more))
      exact ⟨rfl, rfl⟩
  | hash left =>
    cases r with
    | hash right =>
      obtain ⟨rfl, rfl⟩ := left.independent right
      exact ⟨rfl, rfl⟩
  | copy _ left =>
    cases r with
    | copy _ right =>
      cases Option.some.inj (left.symm.trans right)
      exact ⟨rfl, rfl⟩

variable {es fs : List InstructionObservation}

/-- Authorities justify accesses. Their proof witnesses do not change a retirement. -/
theorem Schedule.independent (away : Detached layout s)
    (one : Schedule layout s a env tick t es u) (two : Schedule layout s g env tick t fs v)
    (l : u.rip = returnPC s) (r : v.rip = returnPC s) : es = fs ∧ u = v := by
  induction one generalizing fs v with
  | nil =>
    cases two with
    | nil => exact ⟨rfl, rfl⟩
    | cons head _ =>
      obtain ⟨part, _, inside⟩ := head.location
      exact (away part (by rw [← l]; exact inside)).elim
  | cons head _ ih =>
    cases two with
    | nil =>
      obtain ⟨part, _, inside⟩ := head.location
      exact (away part (by rw [← r]; exact inside)).elim
    | cons next later =>
      obtain ⟨rfl, rfl⟩ := head.independent next
      obtain ⟨rfl, rfl⟩ := ih later l r
      exact ⟨rfl, rfl⟩

end Discv5.DeriveKeys.X86_64


namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)


open Crypto.X86_64 (byteView ReportedAccess)
open Crypto.Baseline (CallAccess)

variable {auth : MsgFinish.X86_64.Authority} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Cpu} {i : Input} {c : Driver auth l code d b initial}

theorem derive_segment {s t ys q j src}
      (call : AtChild initial.rip l q .derive s)
      (work : q.work = l.scratch.base)
      (state : q.state = l.state)
      (slot : q.slot = (challengeSlot l j).base)
      (signed : Authenticator i j src)
      (path : DeriveKeys.X86_64.Derived c.derive initial.rip l q i j s t ys) :
    Segment c i [.child .derive] s t := by
  obtain ⟨x,entry,_,run⟩ := path.model
  refine Block.single (.derive x entry run) (.derive call work state slot signed path) ?_
  intro e v other
  cases other with
  | derive y start alt =>
    have detached := x.continuation
    unfold DeriveKeys.X86_64.Invocation.Scheduled at alt run
    rw [start,← entry] at alt
    obtain ⟨rfl,rfl⟩ := DeriveKeys.X86_64.Schedule.independent detached alt.1 run.1 alt.2 run.2
    exact ⟨rfl,rfl⟩

end Discv5.OnHandshake.X86_64
