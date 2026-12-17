import ImportedProofs.Discv5NodesSend.X86_64RecSafe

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
variable {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))} {u w v : Cpu} {k : Nat} {rec : Record} {d : Round}

def CopySafe (auth : MsgFinish.X86_64.Authority) (l : Layout) (code : Address → Prop) (s : Cpu)
    (xs : List Copy.X86_64.Observation) : Prop :=
  ∀ ev ∈ xs, Copy.X86_64.Granted (copyAuthority auth) s ev ∧
    (∀ j < ev.width, code (ev.fetch + BitVec.ofNat 64 j)) ∧ Covers (privateByte l) ev.read ∧
    ∀ q, ev.write = some q → privateByte l q

theorem safe_copy (h : Entry auth r c initial) (path : CopiedAt auth l r initial k rec d s u w)
    (fit : k < r.records.length) (item : rec = r.records[k]) :
    CopySafe auth l code (copyCall initial.rip u) d.copy := by
  have atCopy : Borrowed l r initial k rec u := ⟨_,_,path.selected,path.recordRun⟩
  have mapping := h.env.copyMap _ _ _ atCopy fit item
  have args := path.copyArgs
  have o := h.env.origin
  have src := args.lease.source o.space.inner.valid
  have room : (assembled r k).length + rec.bytes.length ≤ (response r).payload.length := by
    rw [item]
    exact assembled_space fit
  have out := slice o.space room
  have safe := links.copy.memorySafety (copyAuthority auth) (copyCall initial.rip u) w d.copy path.copyEntry path.copyRun
  intro ev hit
  have ok := safe.1 ev hit
  refine ⟨ok,fun j hj => mapping.text _ (ok.1 j hj).1,?_,?_⟩
  · intro q n eq j hj
    rcases (ok.2.1 q n eq j hj).1 with loc|slot
    · rw [args.input] at loc
      exact private_state (src.2 _ loc)
    · rw [Copy.X86_64.stack,args.sp] at slot
      exact private_stack (.inl (return_in o.space o.arch slot))
  · intro q eq
    have loc := (ok.2.2 q eq).1
    rw [args.output] at loc
    exact private_scratch (out.inside.2 q loc)

end Discv5.NodesSend.X86_64
