import ImportedProofs.Discv5NodesSend.X86_64Permit

namespace Discv5.NodesSend.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

open SendMessage (Covers)
variable {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))} {u w b v : Cpu} {e : Opening}

def IdSafe (l : Layout) (code : Address → Prop) (ev : ReqidOut.X86_64.Access) :=
  (∀ n < ev.length, code (ev.pc + BitVec.ofNat 64 n)) ∧
    Covers (privateByte l) ev.read ∧ Covers (privateByte l) ev.write

theorem safe_id (h : Interface auth r c initial) (path : OpenedAt auth l r initial e u w b) :
    ∀ ev ∈ e.idBytes, ReqidOut.X86_64.Granted (access auth) (first initial) ev ∧ IdSafe l code ev := by
  have o := h.origin
  have args := o.id_args
  have mapping := h.idMap
  intro ev listed
  have ok := (links.finish.memorySafety (access auth) (first initial) u e.idBytes
    path.idEntry path.idRun).1 ev listed
  refine ⟨ok,?_,?_,?_⟩
  · intro n hn
    rcases (ok.2.1 n hn).1 with hit|hit
    · exact mapping.text _ (by simp) _ hit
    · exact mapping.text _ (by simp) _ hit
  · intro q n eq j hj
    rcases (ok.2.2.1 q n eq j hj).1 with h|h|h|h
    · exact private_scratch (args.scratch_in o.space h)
    · exact private_scratch (args.metadata o.space h)
    · exact private_stack (args.stack_in o.space h)
    · rw [ReqidOut.X86_64.returnSlot,args.sp] at h
      exact private_stack (.inl (return_in o.space o.arch h))
  · intro q n eq j hj
    rcases (ok.2.2.2 q n eq j hj).1 with h|h
    · exact private_scratch (args.scratch_out o.space h)
    · exact private_stack (args.stack_in o.space h)

def WordSafe (l : Layout) (code : Address → Prop) (ev : RLPUInt.X86_64.Access) :=
  (∀ n < ev.width, code (ev.ip + BitVec.ofNat 64 n)) ∧
  (∀ q, ev.read = some q → ∀ j < 8, privateByte l (q + BitVec.ofNat 64 j)) ∧
  ∀ q byte, ev.write = some (q,byte) → privateByte l q

theorem safe_total (h : Interface auth r c initial) (path : OpenedAt auth l r initial e u w b) :
    ∀ ev ∈ e.total, RLPUInt.X86_64.Granted (scalarAuthority auth) (scalarCall initial.rip u) ev ∧ WordSafe l code ev := by
  have o := h.origin
  have args := path.totalArgs
  have atId : Identified l r initial u := ⟨_,path.idRun⟩
  have mapping := h.totalMap _ atId
  intro ev listed
  have ok := (links.scalar.memorySafety (scalarAuthority auth) (scalarCall initial.rip u) w e.total
    path.totalEntry path.totalRun).1 ev listed
  refine ⟨ok,?_,?_,?_⟩
  · exact fun n hn => mapping.text _ (ok.2.1 n hn).1
  · intro q eq j hj
    have hit := ((ok.2.2.1 q eq).2 j hj).1
    rw [RLPUInt.X86_64.returnSlot,args.sp] at hit
    exact private_stack (.inl (return_in o.space o.arch hit))
  · intro q byte eq
    have hit := (ok.2.2.2 q byte eq).1
    rw [args.output] at hit
    exact private_scratch ((slice o.space (space_total r)).inside.2 _ hit)

def HeaderSafe (l : Layout) (code : Address → Prop) (ev : RLPHeader.X86_64.Access) :=
  (∀ n < ev.width, code (ev.ip + BitVec.ofNat 64 n)) ∧
  (∀ q, ev.read = some q → ∀ j < 8, privateByte l (q + BitVec.ofNat 64 j)) ∧
  ∀ q byte, ev.write = some (q,byte) → privateByte l q

theorem safe_list (h : Interface auth r c initial) (path : OpenedAt auth l r initial e u w b) :
    ∀ ev ∈ e.header, RLPHeader.X86_64.Granted (headerAuthority auth) (headerCall initial.rip w) ev ∧ HeaderSafe l code ev := by
  have o := h.origin
  have args := path.listArgs
  have atId : Identified l r initial u := ⟨_,path.idRun⟩
  have atTotal : Counted l r initial w := ⟨_,_,atId,path.totalRun⟩
  have mapping := h.listMap _ atTotal
  intro ev listed
  have ok := (links.header.memorySafety (headerAuthority auth) (headerCall initial.rip w) b e.header
    path.listEntry path.listRun).1 ev listed
  refine ⟨ok,?_,?_,?_⟩
  · exact fun n hn => mapping.text _ (ok.2.1 n hn).1
  · intro q eq j hj
    have hit := ((ok.2.2.1 q eq).2 j hj).1
    rw [RLPHeader.X86_64.returnSlot,args.sp] at hit
    exact private_stack (.inl (return_in o.space o.arch hit))
  · intro q byte eq
    have hit := (ok.2.2.2 q byte eq).1
    rw [args.output] at hit
    exact private_scratch ((slice o.space (space_header r)).inside.2 _ hit)

end Discv5.NodesSend.X86_64
