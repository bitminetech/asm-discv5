import ImportedProofs.Discv5OnHandshake.PairSuffix
import ImportedProofs.Discv5OnHandshake.X86_64VerifyTrace
import ImportedProofs.Discv5OnHandshake.X86_64DecoderTrace
import ImportedProofs.Discv5OnHandshake.X86_64TableTrace
import ImportedProofs.Discv5OnHandshake.X86_64CallTrace
import ImportedProofs.Discv5OnHandshake.X86_64OpenTrace
import ImportedProofs.Discv5OnHandshake.X86_64DispatchTrace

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

variable {other s' t' : Cpu} {d' : SendMessage.Input} {b' : HandleMessage.Directory}
  {c' : Driver auth l code d' b' other} {j : Input} {e f : Event}

inductive Paired (c : Driver auth l code d b initial) (c' : Driver auth l code d' b' other) (i j : Input) :
    Part Access → Cpu × Cpu → Event × Event → Cpu × Cpu → Prop where
  | native {s s' t t' ops} :
      Paired c c' i j (.native ops) (s,s') (.native ops,.native ops) (t,t')
  | probe {s s' t t' xs} :
      Paired c c' i j (.child .probe) (s,s') (.probe xs,.probe xs) (t,t')
  | node {s s' t t' xs} :
      Paired c c' i j (.child .node) (s,s') (.node xs,.node xs) (t,t')
  | sender {s s' t t' xs} :
      Paired c c' i j (.child .sender) (s,s') (.copy xs,.copy xs) (t,t')
  | recipient {s s' t t' xs} :
      Paired c c' i j (.child .recipient) (s,s') (.copy xs,.copy xs) (t,t')
  | derive {s s' t t' xs} :
      Paired c c' i j (.child .derive) (s,s') (.derive xs,.derive xs) (t,t')
  | put {s s' t t' xs} :
      Paired c c' i j (.child .put) (s,s') (.put xs,.put xs) (t,t')
  | add {s s' t t' xs} :
      Paired c c' i j (.child .add) (s,s') (.add xs,.add xs) (t,t')
  | verify {s s' t t' xs} :
      Paired c c' i j (.child .verify) (s,s') (.verify xs,.verify xs) (t,t')
  | equal {s s' t t' xs} (data : Model.ByteEqual.X86_64.dataReads s xs = Model.ByteEqual.X86_64.dataReads s' xs) :
      Paired c c' i j (.child .equal) (s,s') (.equal xs,.equal xs) (t,t')
  | decode {s s' t t' e f log}
      (left : DecoderReport c i s t e log) (right : DecoderReport c' j s' t' f log) :
      Paired c c' i j (.child .decode) (s,s') (e,f) (t,t')
  | decrypt {s s' t t' xs ys} (agree : OpenTrace (.decrypt xs) (.decrypt ys)) :
      Paired c c' i j (.child .openMessage) (s,s') (.decrypt xs,.decrypt ys) (t,t')
  | dispatch {s s' t t' xs ys x y} (left : UsesKey i x) (right : UsesKey j y)
      (valid : authenticated i x) (valid' : authenticated j y) (clear : plaintext i x = plaintext j y)
      (agree : DispatchPair c c' i j x y s s' t t' xs ys) :
      Paired c c' i j (.child .dispatch) (s,s') (.dispatch xs,.dispatch ys) (t,t')

def Coupled (c : Driver auth l code d b initial) (c' : Driver auth l code d' b' other) (i j : Input)
    (op : Part Access) (start : Cpu × Cpu) (events : Event × Event) (stop : Cpu × Cpu) :=
  Audit c i op start.1 events.1 stop.1 ∧ Audit c' j op start.2 events.2 stop.2 ∧
    Paired c c' i j op start events stop

theorem pair_one (a : Boundary c i) (b : Boundary c' j) (same : Comparable c c' i j)
    (op : Part Access) (s s' : Cpu) (e f : Event) (t t' : Cpu)
    (before : RequestDispatch.Prefix (Step c i) ((plan l initial).parts i) initial op s)
    (prior : RequestDispatch.Prefix (Step c' j) ((plan l initial).parts i) other op s')
    (first : Audit c i op s e t) (second : Audit c' j op s' f t') :
    Coupled c c' i j op (s,s') (e,f) (t,t') := by
  refine ⟨first,second,?_⟩
  rw [same_parts a b same] at prior
  have seen : Both c c' i j op s s' := ⟨before,prior⟩
  cases op with
  | native => cases first; cases second; exact .native
  | child port =>
    cases port with
    | probe =>
      have eq := probe_trace same seen first second
      subst f
      cases first
      exact .probe
    | node =>
      have eq := node_trace same seen first second
      subst f
      cases first
      exact .node
    | sender =>
      have eq := sender_trace same seen first second
      subst f
      cases first
      exact .sender
    | recipient =>
      have eq := recipient_trace same seen first second
      subst f
      cases first
      exact .recipient
    | derive =>
      have eq := derive_trace a b same seen first second
      subst f
      cases first
      exact .derive
    | put =>
      have eq := put_trace same seen first second
      subst f
      cases first
      exact .put
    | add =>
      have eq := add_trace a b same seen first second
      subst f
      cases first
      exact .add
    | verify =>
      have eq := verify_trace a b same seen first second
      subst f
      cases first
      exact .verify
    | decode =>
      obtain ⟨_,one,two⟩ := decode_trace a b same seen first second
      exact .decode one two
    | equal =>
      obtain ⟨rfl,_,rfl,reads⟩ := equal_trace same seen first second
      exact .equal reads
    | openMessage =>
      have aligned := open_trace a b same seen first second
      cases first; cases second
      exact .decrypt aligned
    | dispatch =>
      have left := first
      have right := second
      cases first; cases second
      obtain ⟨_,_,x,y,ok,ok',clear,agree⟩ := dispatch_trace same seen left right
      exact .dispatch x y ok ok' clear agree

theorem paired {es fs} (a : Boundary c i) (b : Boundary c' j) (same : Comparable c c' i j)
    (left : Execution c i es t) (right : Execution c' j fs t') :
    es.length = fs.length ∧ es.flatMap Event.localOps = fs.flatMap Event.localOps ∧
    Chain (Coupled c c' i j) ((plan l initial).parts i) (initial,other) (es.zip fs) (t,t') := by
  have one := ((handshake_complete a).2 _ _ left).1
  have two := ((handshake_complete b).2 _ _ right).1
  rw [← same_parts a b same] at two
  exact ⟨one.length.trans two.length.symm,(local_trace one).trans (local_trace two).symm,
    pair_suffix raw_step raw_step (pair_one a b same) (before := []) rfl (.nil _) (.nil _) one two⟩

end Discv5.OnHandshake.X86_64
