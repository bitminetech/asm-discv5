import ImportedProofs.Secp256k1Sign.WhoReplyPairRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)
open Discv5.PacketEncode.RISCV64 (ramView)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxRecDepth 54000
set_option maxHeartbeats 5300000
attribute [local irreducible] PacketEncode.reference IDSign.reference publicKey

variable {layout other : TranslatedMemory} {ordinary memory : Addr → Prop}
    {r : Runtime layout ordinary} {d : Runtime other memory} {p : Placement}
    {m n m' n' : RegisterMachine} {s t : CPU} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Addr → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.RISCV64.Binding}
    {a b c e : PartySpace}

open Discv5.PacketEncode.RISCV64 (translation)
open Discv5.Reseed.RISCV64 (PeerWrite)

variable {R : ReplyPlan} {w : ReplyStates}

open Discv5.Reseed.RISCV64 (projected_read)
open Discv5.RecordChange.RISCV64 (WrapperReturnABI exitState)

def ReturnedBytes (i : Input) (code : Addr → Prop) (u : CPU) :=
  ∃ view, Correct i (scanLoan i.layout code) view ∧
    ∀ q, held i q ∨ i.layout.actions.Contains q → u.mem.read8 q = view.read8 q

theorem Sent.bytes {u : CPU} {a : PartySpace}
    (h : Sent r p i (scanLoan i.layout code) s n)
    (right : NonceRights r p a i j code m) (same : u = exitState (scanEnd r s n)) :
    ReturnedBytes i code u := by
  refine ⟨ramView p n,h.correct,?_⟩
  intro q hit
  rw [same,h.unchanged]
  have seen : layout.observed q := by rw [← right.map]; exact right.visible q hit
  have back : layout.backing q = p.physical q := by rw [← right.map]; rfl
  have eq : (scanEnd r s n).mem.read8 q = (n.mem[(layout.backing q).toNat]?).getD 0 :=
    projected_read seen
  rw [back] at eq
  exact eq

theorem ReplyRun.finished (h : ReplyRun r R i j pt keys sig code s m w) :
    route i = .packet (older i) true ∧
      ∃ u n, r.localRun 158 w.sequence.message.wire.delivery.scanned u .exit n ∧ Running r n (exitState u) ∧
        WrapperReturnABI r.initial (exitState u) ∧ ReturnedBytes i code (exitState u) ∧
        (exitState u).mem = u.mem := by
  have sent := h.rest.rest.rest.rest.message.finish.delivered
  obtain ⟨n,path,done⟩ := sent.result.native
  exact ⟨sent.result.branch,_,n,path,done,sent.result.abi,
    sent.result.bytes sent.rights rfl,sent.result.unchanged⟩

end Discv5.OnWhoareyou.RISCV64
