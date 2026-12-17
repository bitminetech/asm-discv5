import ImportedProofs.Discv5NodesPack.RISCV64EmitRule

noncomputable section

namespace Discv5.NodesPack.RISCV64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}


open PacketEncode.RISCV64 (fixedRegs)

variable {n k : Nat} {j : SiteIndex} {R : Request} {I : Input}

structure Entry (base : Address) (c : Driver p l code R I) (initial : Machine) (flag : Word) : Prop where
  origin : Start p base l I R flag code initial
  guard : ∀ op s, Reached base c initial flag op s → (∀ t, Kept s t → t.mem = s.mem → Ready p t base (link initial))
  exit : ∀ n r i s, Reached base c initial flag (.localOps .finish) s →
    Inv p base l code initial flag (.leave n r i) s →
    ExitPlatform p initial (result base (num n) s) base
  inspect : ∀ n r i k rec ok s, Reached base c initial flag (.read (r.start+k) rec ok) s →
    Inv p base l code initial flag (.scan n r i k) s → Choice r k rec ok →
    ReadGrant p base l code initial r k rec s
  mapping : ∀ n r i s, Reached base c initial flag (.emit n (packet r)) s →
    Inv p base l code initial flag (.send n r i) s → feed I R n = prepare i (packet r) →
    ∃ v : l.Valid (feed I R n), NodesSend.RISCV64.PackHost (childPC base .send) v (packet r) (c n) (emitCall base l r s)

variable {c : Driver p l code R I}

theorem Entry.rules (h : Entry base c initial flag) :
    Rules (Step base c initial) (Audit base c initial) flag R I initial (Inv p base l code initial flag) := by
  have o := h.origin
  intro fromPhase op toPhase edge s pre w
  cases edge with
  | enter =>
    change s = initial at w
    subst s
    exact boot o
  | beginGroup => exact begin_rule w (h.guard _ _ pre)
  | accept fit =>
    have choice := accepted (show Group _ _ _ _ _ _ _ _ _ _ _ _ from w).here.mem.inputs.data.ready fit
    exact read_rule o w choice (h.inspect _ _ _ _ _ _ _ pre w choice)
  | reject eq =>
    have choice := rejected (show Group _ _ _ _ _ _ _ _ _ _ _ _ from w).here.mem.inputs.data.ready eq
    exact read_rule o w choice (h.inspect _ _ _ _ _ _ _ pre w choice)
  | atEnd eq => exact at_end w (h.guard _ _ pre) eq
  | skip eq => exact skip_rule w (h.guard _ _ pre) eq
  | count ne => exact count_rule w (h.guard _ _ pre) ne
  | emit eq => exact emit_rule o w eq (h.guard _ _ pre) (h.mapping _ _ _ _ pre w eq)
  | again ne => exact again_rule w (h.guard _ _ pre) ne
  | leave eq => exact leave_rule w (h.guard _ _ pre) eq
  | finish => exact finish_rule o w (h.guard _ _ pre) (h.exit _ _ _ _ pre w)

theorem Entry.complete (h : Entry base c initial flag) :
    (∃ es t, Execution base c initial flag es t) ∧
    ∀ es t, Execution base c initial flag es t →
      Chain (Audit base c initial) (script flag R) initial es t ∧ Result p base l code initial (reference R).length t :=
  h.rules.complete h.origin.data.data.ready rfl

end Discv5.NodesPack.RISCV64
