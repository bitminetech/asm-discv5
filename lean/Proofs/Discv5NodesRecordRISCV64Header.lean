import Proofs.Discv5NodesRecordRISCV64Guard
import Proofs.Discv5NodesRecordGuard

namespace Discv5.NodesRecord.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept)
open Discv5.Bucket.RISCV64 (pushState)

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

abbrev Live := NodeAdd.RISCV64.Stable

/-- The header needs only the item kind, a disjoint save area,
and the instruction and stack services supplied by the Linux mapping. -/
structure HeaderEntry (l : Layout) (p : Placement) (s : Machine) (base : Address) : Prop where
  save : SaveEntry p s base
  target : l.target = .riscv64
  sp : stackPointer s = l.sp
  work : s.regs.get? .x10 = some l.workspace.base
  item : s.regs.get? .x11 = some l.item.base
  request : s.regs.get? .x12 = some l.request.base
  lookup : s.regs.get? .x13 = some l.lookup
  kind : mappedBytes (view p s) (l.item.base) 8 = l.tag
  distinct : DistinctSlots p s
  itemApart : ∀ a b, l.item.Contains a → (stack s).Contains b → p.physical a ≠ p.physical b
  linkReg : s.regs.get? .x1 = some (link s)
  linkAligned : (link s).toNat % 2 = 0
  user : s.regs.get? .cur_privilege = some .User
  profile : ∀ t, Live p s t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRam : ∀ t, Live p s t → ∀ a width, (width = 2 ∨ width = 4) → Span (callerCode base) a width →
    OrdinaryRead (view p t) t a width (.InstructionFetch ())
  readAddress : ∀ t, Live p s t → ∀ addr, (stack s).Contains addr ∨ l.item.Contains addr →
    (transform_effective_address (.Virtaddr addr) (.Load .Data)).run t = .ok (.Virtaddr addr) t
  dataProfile : ∀ t, Live p s t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    (translationMode .User).run t = .ok mode t
  readRam : ∀ t, Live p s t → ∀ a, Span (stack s) a 8 ∨ Span l.item a 8 → a.toNat % 8 = 0 →
    ReadAt (view p t) t a (p.physical a) 8 (.Load .Data)

theorem widen {s t : Machine} (small : Bucket.RISCV64.Kept s t) : Kept s t := by
  refine ⟨?_,small.tags,small.effects,small.cycles,small.nondeterminism⟩
  intro r allowed
  apply small.registers r
  cases r <;> first | rfl | contradiction

theorem mappedBytes_congr_at {m n : LinuxMapping} (a : Address) (width : Nat)
    (same : ∀ j < width, m.byteAt (a + BitVec.ofNat 64 j) = n.byteAt (a + BitVec.ofNat 64 j)) :
    mappedBytes m a width = mappedBytes n a width := by
  induction width generalizing a with
  | zero => rfl
  | succ width ih =>
    have first : m.byteAt a = n.byteAt a := by
      simpa only [BitVec.add_zero] using same 0 (by omega)
    cases width with
    | zero => exact first
    | succ width =>
      have rest := ih (a + 1#64) (fun j hj => by
        rw [show a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (1 + j) from address_offset a 1 j]
        exact same (1 + j) (by omega))
      change (mappedBytes m (a + 1#64) (width + 1) ++ m.byteAt a) =
        (mappedBytes n (a + 1#64) (width + 1) ++ n.byteAt a)
      rw [rest, first]

variable {l : Layout} {p : Placement} {s t u : Machine} {base : Address}

theorem after_local (live : Live p s t) (kept : Kept t u) (mem : u.mem = t.mem) : Live p s u :=
  ⟨live.1.trans kept,live.2.trans (.same mem)⟩

theorem after_restore (live : Live p s t) (restored : Stable p t u) : Live p s u :=
  ⟨live.1.trans (widen restored.1),live.2.trans restored.2⟩

theorem HeaderEntry.ready (h : HeaderEntry l p s base) (live : Live p s t)
    (loaded : ImageMapped (view p t) base linkedBytes) : Ready p t base (link s) :=
  ⟨h.save.callerValid,h.save.alignment,h.save.outside,loaded,(h.profile t live).1,
    (h.profile t live).2,h.fetchRam t live⟩

theorem image_same (loaded : ImageMapped (view p t) base linkedBytes) (mem : u.mem = t.mem) :
    ImageMapped (view p u) base linkedBytes := by
  have eq : view p u = view p t := by simp only [view,mem]
  rwa [eq]

theorem HeaderEntry.restore (h : HeaderEntry l p s base) (live : Live p s t)
    (loaded : ImageMapped (view p t) base linkedBytes)
    (saved : ∀ a, (stack s).Contains a → t.mem[(p.physical a).toNat]? =
      (pushState p s base 13).mem[(p.physical a).toNat]?) : RestoreEntry p s t base :=
  ⟨fun _ stable mem => h.ready (after_restore live stable) (image_same loaded mem),
    (live.1.registers .cur_privilege rfl).trans h.user,
    fun u stable a inside => h.readAddress u (after_restore live stable) a (.inl inside),
    fun u stable => h.dataProfile u (after_restore live stable),
    fun u stable a span => h.readRam u (after_restore live stable) a (.inl span),
    saved_after h.save h.distinct saved,h.linkReg,h.linkAligned⟩

theorem HeaderEntry.read (v : l.Valid) (h : HeaderEntry l p s base) (live : Live p s t) :
    WordRead p t (l.item.base) := by
  have span : Span l.item (l.item.base) 8 := fun _ hi => Layout.tag_byte v hi
  have first : l.item.Contains (l.item.base) := by simpa using span 0 (by decide)
  exact ⟨(live.1.registers .cur_privilege rfl).trans h.user,h.dataProfile t live,
    h.readAddress t live _ (.inr first),(h.readRam t live _ (.inr span) (Layout.item_aligned v)).ordinary,
    Layout.item_aligned v⟩

theorem HeaderEntry.kind_after (v : l.Valid) (h : HeaderEntry l p s base) (frame : Frame p s t) :
    mappedBytes (view p t) (l.item.base) 8 = l.tag := by
  apply Eq.trans _ h.kind
  apply mappedBytes_congr_at
  intro i hi
  have same := frame.outside (p.physical (l.item.base+BitVec.ofNat 64 i))
    (fun ⟨b,hb,eq⟩ => h.itemApart _ b (Layout.tag_byte v hi) hb eq)
  exact congrArg (fun o : Option (BitVec 8) => o.getD 0) same

end Discv5.NodesRecord.RISCV64
