import ImportedProofs.Discv5SendMessage.Prelude

namespace Discv5.SendMessage
open Crypto.Baseline (Address Region)
open Arm64 (Memory)
open PacketEncode (Bytes SameBytes)
open Layout (atOffset)

variable {l : Layout} {i : Input} {r m n t u b : Memory} {code : Address → Prop}
    {off size j : Nat}

theorem Header.keep (hdr : Header l i m) (v : l.Valid i) (write : ScratchWrite l m n off size)
    (fit : off+size ≤ 65536) (pos : 0 < size)
    (away : (1216 ≤ off ∧ off+size ≤ 1232) ∨ 1272 ≤ off) :
    Header l i n := by
  have iv : SameBytes m n l.iv := write.keeps v fit pos (by decide) (by decide) (by omega)
  have flag : SameBytes m n (atOffset l.scratch 1232 8) :=
    write.keeps v fit pos (by decide) (by decide) (by omega)
  have src : SameBytes m n l.outgoingId :=
    write.keeps v fit pos (by decide) (by decide) (by omega)
  refine ⟨?_,iv.initial_bytes (by change (draw i _ 16).toList.length ≤ 16; simp) hdr.iv,
    src.initial_bytes (by change i.localId.toList.length ≤ 32; simp) hdr.source⟩
  rw [flag_addr]
  exact (flag.first (Nat.le_refl 8)).trans ((congrArg m.read64 (flag_addr l).symm).trans hdr.flag)

structure Prepared (l : Layout) (i : Input) (r m : Memory) : Prop where
  header : Header l i m
  body : ReadyBody m l i
  state : StateChange l r m (reference i).next (reference i).update
  borrowed : Borrowed l r m

theorem session_prepared (v : l.Valid i) (hit : selected i = some j)
    (initial : Inputs r l i) (f : Front l i r m)
    (write : Stamped l i j code m n)
    (head : ScratchOnly l n t 1216 4) (count : CountBytes l i j t)
    (tail : DrawEffect l i code t u .suffix (i.start+1)) : Prepared l i r u := by
  obtain ⟨body,state⟩ := prepare_session v hit initial f.generated f.plain write head count tail
  have a := f.header.keep v (head.scratch.before write.scratch) (by decide) (by decide) (by decide)
  have b := a.keep v (tail.scratch v) (by decide) (by decide) (by decide)
  exact ⟨b,body,state,(((f.borrowed.trans (write.borrowed v (selected_bound hit))).trans
    (head.borrowed v (by decide) (by decide) (by decide))).trans (tail.borrowed v))⟩

theorem probe_prepared (v : l.Valid i) (miss : selected i = none) (f : Front l i r b)
    (nonce : DrawEffect l i code b m .nonce (i.start+1))
    (key : DrawEffect l i code m n .key (i.start+2))
    (head : ScratchOnly l n t 13096 24) (words : ProbeWords t l)
    (body : DrawEffect l i code t u .message (i.start+3)) :
    Prepared l i r u := by
  obtain ⟨data,state⟩ := prepare_probe v miss f.generated nonce key head words body
  have a := f.header.keep v (nonce.scratch v) (by decide) (by decide) (by decide)
  have c := a.keep v (key.scratch v) (by decide) (by decide) (by decide)
  have e := c.keep v head.scratch (by decide) (by decide) (by decide)
  have g := e.keep v (body.scratch v) (by decide) (by decide) (by decide)
  have kept := (f.borrowed.trans (nonce.borrowed v)).trans (key.borrowed v)
  exact ⟨g,data,state,(kept.trans (head.borrowed v (by decide) (by decide) (by decide))).trans
    (body.borrowed v)⟩

theorem output_keeps (write : ScratchOnly l m n 6776 24)
    {region : Region} (read : Layout.ReadLoan l region) : SameBytes m n region := by
  rcases read.contained with st|sc
  · exact write.state.inside st
  · apply Changes.agree write.scratch sc.1 sc.2
    intro q h a
    apply read.output q
    refine ⟨?_,h⟩
    change (atOffset l.scratch 6776 24).Contains q at a
    simp only [Layout.output,atOffset,Region.Contains] at a ⊢
    omega

theorem body_kept (v : l.Valid i) (body : ReadyBody m l i) (write : ScratchOnly l m n 6776 24) :
    ReadyBody n l i := by
  have nonce : SameBytes m n l.nonce :=
    write.scratch.keeps v (by decide) (by decide) (by decide) (by decide) (by decide)
  have key := output_keeps write (Layout.key_read v 0)
  have msg := output_keeps write (Layout.message_read v (selected i) 0)
  exact ⟨nonce.initial_bytes (by change (material i).nonce.toList.length ≤ 12; simp) body.nonce,
    key.initial_bytes (by change (material i).key.toList.length ≤ 16; simp) body.key,
    msg.list (Layout.message_valid v 0) (Nat.le_refl _) body.message⟩

structure AtEncoder (l : Layout) (i : Input) (r n : Memory) : Prop where
  header : ReadyHeader n l i
  body : ReadyBody n l i
  queue : Queue n l i
  state : StateChange l r n (reference i).next (reference i).update
  stable : SameBytes r n l.actions

theorem at_encoder (v : l.Valid i) (initial : Inputs r l i) (prep : Prepared l i r m)
    (write : ScratchOnly l m n 6776 24) (size : n.read64 l.output.base = 1304) :
    AtEncoder l i r n := by
  have kept := prep.borrowed.trans (write.borrowed v (by decide) (by decide) (by decide))
  obtain ⟨queue,dst,_⟩ := kept.inputs v initial
  have head := prep.header.keep v write.scratch (by decide) (by decide) (by decide)
  exact ⟨⟨head.flag,head.iv,head.source,dst,size⟩,body_kept v prep.body write,queue,
    prep.state.preserved v write.state,kept.queue⟩

end Discv5.SendMessage
