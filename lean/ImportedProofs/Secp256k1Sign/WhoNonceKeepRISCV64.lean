import ImportedProofs.Secp256k1Sign.WhoAtNonceRISCV64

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


open Discv5.RecordChange.RISCV64 (project)
variable {idx : Fin 32} {out out' : PacketEncode.Output} {code : Addr → Prop}
attribute [local irreducible] PacketEncode.reference

open Discv5.RecordChange.RISCV64 (copy_projection)
open Discv5.Copy.RISCV64 (Entry Call)

def SavedBytes (s u : CPU) :=
  ∀ q, savedAt s q → u.mem.read8 q = (RecordChange.RISCV64.openedState s).mem.read8 q

theorem NonceStart.after_copy (h : NonceStart r i idx keys out s m n)
    (g : RequestDispatch.Space i.layout i.send code)
    (rights : NonceRights r p a i idx code n)
    (run : Call (target r.link r.initial.pc .copyNonce) n z ev) :
    let t := projection layout z (invoke r .copyNonce .copyNonce s)
    Running r z t ∧ Sending r.initial i idx.val t ∧ t.pc = r.initial.pc + 484 ∧
      SavedBytes r.initial t := by
  have live := h.issued.running
  let u := invoke r .copyNonce .copyNonce s
  have view : VirtualState (translation p a.seen a.owned) n u := by
    rw [rights.map]
    exact live.mapped
  have projected := copy_projection rights.entry run view
  obtain ⟨active,ip,moved⟩ := h.call.leave view.regs projected.mapped.regs rights.entry run
  have valid := (RequestDispatch.nonce_transfer g idx).output.1
  have keep (q : Addr) (apart : savedAt r.initial q ∨ (r.initial.mem.perm q).x = true) :
      (projection (translation p a.seen a.owned) z u).mem.read8 q = u.mem.read8 q := by
    by_cases seen : a.seen q
    · have off := rights.clear q (apart.imp_right Or.inr)
      exact (projected.mapped.ram q seen).symm.trans
        ((moved.frame q (fun k hk => off _ (caller_region_contains_offset _ valid k hk))).trans
          (view.ram q seen))
    · simp only [projection,projectedCPU,projectedMemory,Arm64.Memory.read8,translation,seen,↓reduceIte]
  rw [rights.map] at keep active ip projected
  change Projected layout p.ordinary n z u at projected
  rw [rights.ram] at projected
  refine ⟨live.resume projected ?_,active,ip,?_⟩
  · intro q exec
    rw [← live.permission] at exec
    exact keep q (.inr exec)
  · intro q hit
    apply Eq.trans (keep q (.inl hit))
    rw [show u.mem = s.mem from plain_copy_nonce.invoke_mem r s]
    exact h.sent.saved q hit

open Bucket.ARM64 (write64_bytes)
open Copy.ARM64 (writeBytes_outside)

theorem SavedBytes.stamp (h : SavedBytes s t) (valid : i.layout.Valid i.send)
    (arch : i.layout.isa = .riscv64) (top : i.layout.childSP = frameSP s)
    (mem : u.mem = stamped i idx.val t.mem) : SavedBytes s u := by
  rintro q ⟨b,hb,eq⟩
  have owns : i.layout.own = 112 := by rw [SendMessage.Layout.own,arch]
  have link : i.layout.linkBytes = 0 := by rw [SendMessage.Layout.linkBytes,arch];rfl
  have stack : i.layout.stack.Contains q := by
    rw [eq,← top]
    exact child_stack valid b (by omega) (by omega)
  apply Eq.trans _ (h q ⟨b,hb,eq⟩)
  rw [mem,stamped,write64_bytes]
  apply Eq.trans (b := (marked i idx.val t.mem).read8 q)
  · apply Crypto.ARM64.Imported.read8_of_cell
    apply writeBytes_outside
    rintro ⟨n,hn,e⟩
    change n < 8 at hn
    exact saved_request valid stack idx 128 n (by omega) e
  · have off : q ≠ request i idx.val + 124 := by
      simpa using saved_request valid stack idx 124 0 (by decide)
    simp only [marked,Arm64.Memory.read8,Arm64.Memory.write8,if_neg off]

end Discv5.OnWhoareyou.RISCV64
