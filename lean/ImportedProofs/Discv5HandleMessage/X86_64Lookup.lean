import ImportedProofs.Discv5HandleMessage.X86_64Field

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}

variable {rs : Array Rlp.Reference.Record} {xs : List EthLib.Serialization.Rlp.Item}
  {d : SendMessage.Input}

def lookupState (base : Address) (s : Cpu) :=
  let t := fieldArgsState base s
  (t.push .q (sitePC base 36)).setRip (childPC base .msg_field)

def lookupTrace (base sp : Address) :=
  fieldArgsTrace base ++ [⟨sitePC base 35,5,none,some (sp-8,8)⟩]

theorem lookup_run (entry : SaveEntry initial) (cur : Cursor initial 33 s)
    (valid : canonical (childPC initial.rip .msg_field) = true) :
    Replay initial.rip (continuation initial) s (lookupTrace initial.rip s.regs.rsp) (lookupState initial.rip s) := by
  obtain ⟨a,t⟩ := fieldArgs_run entry cur
  exact a.append (msg_field_jump entry t valid)

theorem table_push (v : l.Valid d) (h : Table l (byteView s.mem) rs body)
    (sep : ∀ k < 8, ¬ l.scratch.Contains (s.regs.rsp-8#64+BitVec.ofNat 64 k)) (link : Address) :
    Table l (byteView (s.mem.writeSize .q (s.regs.rsp-8#64) link)) rs body := by
  apply h.keep
  have keep (k : Nat) (hk : k < 64760) :
      (byteView (s.mem.writeSize .q (s.regs.rsp-8#64) link)).read8
        (l.scratch.base + BitVec.ofNat 64 k) =
      (byteView s.mem).read8 (l.scratch.base + BitVec.ofNat 64 k) := by
    apply Discv5.Bucket.X86_64.writeN_outside s.mem (s.regs.rsp-8#64) _ link 8
    intro j hj eq
    apply sep j hj
    rw [← eq]
    exact Crypto.ARM64.Imported.caller_region_contains_offset _ v.scratch.1 _ (by have := v.room; omega)
  refine ⟨fun j hj => keep _ (by omega),?_⟩
  intro j hj
  dsimp only [OnPong.itemsArea,Layout.atOffset]
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact keep _ (by omega)

theorem lookup_args (base : Address)
    (v : l.Valid d) (live : s.ms = none) (aligned : (s.regs.rsp-8#64).toNat % 16 = 8)
    (direction : s.flags.df = false)
    (valid : (Crypto.Baseline.Region.mk (s.regs.rsp-8#64) 8).Valid)
    (sep : ∀ k < 8, ¬ l.scratch.Contains (s.regs.rsp-8#64+BitVec.ofNat 64 k))
    (work : s.regs.r15 = l.scratch.base)
    (h : Table l (byteView s.mem) rs body) (root : Rlp.Reference.itemAt rs body 0 = .list xs) :
    FieldArgs l (table xs) 0 (lookupState base s) := by
  have after := table_push v h sep (sitePC base 36)
  exact ⟨live,aligned,direction,valid,work,rfl,after.pong root⟩

end Discv5.HandleMessage.X86_64
