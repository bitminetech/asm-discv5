import ImportedProofs.Secp256k1Sign.WhoAuthPairRISCV64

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

variable {dst : Crypto.Baseline.Region} {src : Addr}

def CopyClear (p : Placement) (s : CPU) (i : Input) (dst : Crypto.Baseline.Region) :=
  ∀ q, savedAt s q ∨ i.layout.actions.Contains q ∨ (s.mem.perm q).x = true →
    ∀ x, dst.Contains x → p.physical q ≠ p.physical x

theorem Running.after_copy (h : Running r m u) (kept : Intact r.initial i u)
    (maps : translation p a.seen a.owned = layout) (ram : p.ordinary = ordinary)
    (clear : CopyClear p r.initial i dst) (valid : dst.Valid)
    (moved : Copied p.physical (ramView p m).read8 (ramView p n).read8 dst.base src dst.bytes)
    (projected : Projected (translation p a.seen a.owned) p.ordinary m n u) :
    Running r n (afterID p a u n) ∧ Intact r.initial i (afterID p a u n) := by
  have view : VirtualState (translation p a.seen a.owned) m u := maps.symm ▸ h.mapped
  have keep (q : Addr) (apart : savedAt r.initial q ∨ i.layout.actions.Contains q ∨
      (r.initial.mem.perm q).x = true) : (afterID p a u n).mem.read8 q = u.mem.read8 q := by
    by_cases seen : a.seen q
    · exact (projected.mapped.ram q seen).symm.trans
        ((moved.frame q (fun k hk => clear q apart _ (caller_region_contains_offset _ valid k hk))).trans
          (view.ram q seen))
    · simp only [afterID,projection,projectedCPU,projectedMemory,Arm64.Memory.read8,translation,seen,↓reduceIte]
  refine ⟨?_,kept.valid,kept.queue.trans ⟨kept.valid.actions.1,fun q hit => keep q (.inr (.inl hit))⟩,
    fun q hit => (keep q (.inl hit)).trans (kept.saved q hit)⟩
  unfold afterID at keep ⊢
  rw [maps,ram] at projected
  rw [maps] at keep ⊢
  apply h.resume projected
  intro q exec
  rw [← h.permission] at exec
  exact keep q (.inr (.inr exec))

structure PointRights (r : Runtime layout ordinary) (p : Placement) (a : PartySpace)
    (i : Input) (n : RegisterMachine) : Prop where
  map : translation p a.seen a.owned = layout
  ram : p.ordinary = ordinary
  grant : Copy.RISCV64.Entry (MsgFinish.RISCV64.layout p) (target r.link r.initial.pc .copyPoint) n
  visible : ∀ x, held i x → a.seen x
  unique : ∀ x, held i x → ∀ y, (outgoingPoint i).Contains y → p.physical x = p.physical y → x = y
  clear : CopyClear p r.initial i (outgoingPoint i)

theorem PlainArgs.invoke_mem {b : Segment} {e : Edge} (op : PlainArgs b e)
    (r : Runtime layout ordinary) (s : CPU) : (invoke r b e s).mem = s.mem := by
  change (applyArgs b.ops s).mem = s.mem
  exact op.memory s

structure OfferStart (r : Runtime layout ordinary) (i : Input) (j : Nat)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (s : CPU) (m n : RegisterMachine) : Prop where
  signed : AfterSign r.initial i j pt keys s
  success : IDSign.reference (signing i pt) = .ok sig
  input : i.Valid
  issued : Invoked r 70 .copyPoint .copyPoint s m n
  call : PointCopy r.link r.initial i j (invoke r .copyPoint .copyPoint s)
  cert : Certified i pt keys sig (invoke r .copyPoint .copyPoint s).mem

theorem AfterSign.offer (h : AfterSign r.initial i j pt keys s) (live : Running r m s)
    (input : i.Valid) (ok : IDSign.reference (signing i pt) = .ok sig) :
    ∃ n, OfferStart r i j pt keys sig s m n := by
  have ip : s.pc = r.initial.pc + 218 := by rw [h.pc,ok]; rfl
  obtain ⟨n,issue⟩ := live.invoke 70 plain_copy_point ip
  refine ⟨n,h,ok,input,issue,(h.active.copy_point ip r.link).2.1,?_⟩
  rw [plain_copy_point.invoke_mem]
  exact h.cert sig ok

end Discv5.OnWhoareyou.RISCV64
