import ImportedProofs.Discv5OnPing.X86_64ItemSafe

namespace Discv5.OnPing.X86_64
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
variable {d : Table} {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))} {y : Cpu} {g : Probe}

def FieldSafe (auth : MsgFinish.X86_64.Authority) (l : Layout) (d : Table) (code : Address → Prop) (s : Cpu) (g : Probe) : Prop :=
  (∀ ev ∈ g.field, ∃ site : Fin 16,
    ev.1 = Discv5.Model.MsgField.X86_64.sitePC s.rip site ∧
    ∀ j < (Discv5.Model.MsgField.X86_64.instructionAt site).len, code (ev.1 + BitVec.ofNat 64 j) ∧
      auth.executable (ev.1 + BitVec.ofNat 64 j)) ∧
  (∀ rd ∈ g.field.filterMap Prod.snd,
    Discv5.Requirements.MsgField.X86_64.ReadAllowed (fieldAuthority auth) s d.shape rd ∧
    match rd with
    | .input q n => ∀ j < n, privateByte l (q + BitVec.ofNat 64 j)
    | .returnWord q => ∀ j < 8, privateByte l (q + BitVec.ofNat 64 j))

theorem safe_field (h : Interface auth r d c initial) (path : ProbedPath l d initial g s t y) :
    FieldSafe auth l d code (first initial) g := by
  have o := h.front.origin
  have v := o.space.inner.valid
  have args := o.field_args h.front.incoming
  obtain ⟨read,fetch⟩ := (links.field.memorySafety (fieldAuthority auth) (first initial) d.shape h.front.field_entry).2 _ _ path.field
  constructor
  · intro ev used
    obtain ⟨site,pc,all⟩ := fetch ev used
    exact ⟨site,pc,fun j hj => ⟨h.front.field.text _ (all j hj).1,(all j hj).2.1⟩⟩
  intro rd used
  have ok := read rd used
  refine ⟨ok,?_⟩
  cases rd with
  | returnWord q =>
    intro j hj
    have hit := ok.2.1 j hj
    rw [Discv5.Requirements.MsgField.X86_64.stackExtent,Discv5.Requirements.MsgField.X86_64.stack,args.sp] at hit
    exact private_stack (.inl (return_in o.space o.arch hit))
  | input q n =>
    intro j hj
    rcases ok.2.1 with span|span
    · have hit := span j hj
      rw [Discv5.Requirements.MsgField.X86_64.headerExtent,args.header] at hit
      exact private_scratch ((Table.header_in v).2 _ hit)
    · have hit := span j hj
      rw [Discv5.Requirements.MsgField.X86_64.recordExtent,args.table] at hit
      exact private_scratch ((args.decoded.records_in v).2 _ hit)

end Discv5.OnPing.X86_64
