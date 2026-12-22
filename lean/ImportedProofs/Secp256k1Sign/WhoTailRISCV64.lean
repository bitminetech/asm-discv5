import ImportedProofs.Secp256k1Sign.WhoAtCounterRISCV64

import ImportedProofs.Secp256k1Sign.WhoStoredRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)

set_option maxRecDepth 54000
set_option maxHeartbeats 4400000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {m n z : RegisterMachine} {s t : CPU} {i k : Input}
    {xs : List RequestFind.RISCV64.Access}


open Discv5.PacketEncode.RISCV64 (translation)
open Discv5.RecordChange.RISCV64 (projection)

variable {j : Nat} {side : Party} {u : CPU} {pt qt : Vector UInt8 33}
    {a b : PartySpace} {ev : List Copy.RISCV64.Access}
    {other : TranslatedMemory} {memory} {d : Runtime other memory}
    {m' n' z' : RegisterMachine}

open Discv5.SendMessage (Within)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.RecordChange.RISCV64 (Projected)
open Discv5.Reseed.RISCV64 (projectedCPU projectedMemory)
open Discv5.PacketEncode.RISCV64 (ramView)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference
variable {keys keys' : SessionKeys} {sig sig' : ByteArray} {v : CPU} {w w' : RegisterMachine}

open Discv5.PacketEncode.RISCV64 (seqPlacement)
open Discv5.SendMessage.RISCV64 (PrefixEffect)
variable {q : Placement} {area : DrawSpace} {link : Hash.RISCV64.LinkedImage}

structure CounterStart (r : Runtime layout ordinary) (p : Placement) (a : PartySpace)
    (i : Input) (j : Nat) (pt : Vector UInt8 33) (keys : SessionKeys)
    (sig : ByteArray) (s : CPU) (m : RegisterMachine) : Prop where
  live : Running r m s
  call : CounterCall r.link r.initial i j s
  data : ReadyCounter i pt keys sig s.mem
  kept : Intact r.initial i s
  map : translation p a.seen a.owned = layout
  ram : p.ordinary = ordinary
  visible : ∀ q, held i q → a.seen q
  unique : ∀ x, held i x → ∀ y, i.layout.scratch.Contains y → p.physical x = p.physical y → x = y
  clear : CopyClear p r.initial i (SendMessage.Layout.atOffset i.layout.scratch 1216 4)
  entry : StoreBE.RISCV64.Entry (seqPlacement p) (target r.link r.initial.pc .storeCounter) m

structure TailEntry (r : Runtime layout ordinary) (i : Input) (j : Nat) (pt : Vector UInt8 33)
    (keys : SessionKeys) (sig : ByteArray) (t : CPU) (n z : RegisterMachine) : Prop where
  issued : Invoked r 103 .drawTail .drawTail t n z
  call : SampleCall r.link r.initial i j .suffix 336 (sampleEntry r.link r.initial t .suffix)
  data : ReadySuffix i pt keys sig (sampleEntry r.link r.initial t .suffix).mem
  kept : Intact r.initial i (sampleEntry r.link r.initial t .suffix)

theorem CounterStart.view (h : CounterStart r p a i j pt keys sig s m) :
    VirtualState (translation p a.seen a.owned) m s := by
  rw [h.map]
  exact h.live.mapped

theorem CounterStart.frame {tr} (h : CounterStart r p a i j pt keys sig s m)
    (run : PrefixEffect (seqPlacement p) (target r.link r.initial.pc .storeCounter) m n tr)
    (q : Addr) (away : savedAt r.initial q ∨ i.layout.actions.Contains q ∨
      (r.initial.mem.perm q).x = true) :
    (projection layout n s).mem.read8 q = s.mem.read8 q := by
  rw [← h.map]
  by_cases visible : a.seen q
  · have proj := counter_projection h.view run
    apply (proj.mapped.ram q visible).symm.trans
    apply Eq.trans _ (h.view.ram q visible)
    refine congrArg (fun x => Option.getD x 0) (run.frame (p.physical q).toNat ?_)
    rintro ⟨k,hk,eq⟩
    rw [run.width] at hk
    have room := h.kept.valid.room
    have nonce := SendMessage.offset_within (off := 1216) (n := 4) h.kept.valid.scratch.1
      (by omega) (by decide)
    apply h.clear q away _ (caller_region_contains_offset _ nonce.1 k hk)
    change p.physical q = p.physical (i.layout.nonce.base + BitVec.ofNat 64 k)
    rw [← (h.call.args h.view.regs).1]
    exact BitVec.eq_of_toNat_eq eq
  · simp only [projection,projectedCPU,projectedMemory,Arm64.Memory.read8,translation,visible,↓reduceIte]

theorem CounterStart.leave {tr} (h : CounterStart r p a i j pt keys sig s m)
    (run : PrefixEffect (seqPlacement p) (target r.link r.initial.pc .storeCounter) m n tr)
    (data : CounterBytes i (ramView p n)) :
    ∃ z, TailEntry r i j pt keys sig (projection layout n s) n z := by
  obtain ⟨proj,call,ready⟩ := h.call.to_suffix h.data h.kept.valid h.view h.visible h.unique run data
  obtain ⟨_,ip,_⟩ := h.call.leave h.kept.valid h.view.regs proj.mapped.regs h.unique run
  rw [h.map,h.ram] at proj
  rw [h.map] at call ready ip
  have live := h.live.resume proj (by
    intro q exec
    rw [← h.live.permission] at exec
    exact h.frame run q (.inr (.inr exec)))
  have kept : Intact r.initial i (projection layout n s) :=
    ⟨h.kept.valid,h.kept.queue.trans ⟨h.kept.valid.actions.1,fun x hit => h.frame run x (.inr (.inl hit))⟩,
      fun x hit => (h.frame run x (.inl hit)).trans (h.kept.saved x hit)⟩
  obtain ⟨z,issue⟩ := live.invoke 103 plain_draw_tail ip
  exact ⟨z,issue,call,ready,kept.change (plain_draw_tail.invoke_mem r _)⟩

theorem CounterStart.pair (x : CounterStart r p a i j pt keys sig s m)
    (y : CounterStart d q b k j qt keys' sig' t m') (common : Common r d) (pub : SearchPublic i k) :
    ∃ n n' z z' tr, PrefixEffect (seqPlacement p) (target r.link r.initial.pc .storeCounter) m n tr ∧
      PrefixEffect (seqPlacement q) (target d.link d.initial.pc .storeCounter) m' n' tr ∧
      TailEntry r i j pt keys sig (projection layout n s) n z ∧
      TailEntry d k j qt keys' sig' (projection other n' t) n' z' ∧
      invokeEvents r .drawTail (projection layout n s) = invokeEvents d .drawTail (projection other n' t) := by
  have call := y.call
  have entry := y.entry
  rw [← common.link] at call entry
  obtain ⟨n,n',tr,one,two,data,data'⟩ := x.call.pair call pub common.pc x.view.regs y.view.regs x.entry entry
  rw [common.link] at two
  obtain ⟨z,left⟩ := x.leave one data
  obtain ⟨z',right⟩ := y.leave two data'
  refine ⟨n,n',z,z',tr,one,two,left,right,plain_draw_tail.events common ?_⟩
  rw [left.issued.site,right.issued.site,common.pc]

end Discv5.OnWhoareyou.RISCV64
