import ImportedProofs.Secp256k1Sign.DatagramCallerEffectARM64
import ImportedProofs.Secp256k1Sign.DatagramHandlersARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Discv5.Baseline
open Discv5.Zero.ARM64 (Within)
open Discv5.Bucket.ARM64 (write64_outside)
open Crypto.ARM64.Imported (read8_of_cell)

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

open Crypto.ARM64.Imported (canExec_cells_eq read32_of_cells)

variable {r : Region} {n : Nat} {pc : Address} {m v : Memory} {prog : Program} {i : Instr}

theorem handler_site (len : r.size = 4*n) (lo : r.base.toNat%4 = 0)
    (ok : pc.toNat%4 = 0) (inside : r.Contains pc) :
    ∃ j : Fin n, pc = r.base + BitVec.ofNat 64 (4*j.val) := by
  obtain ⟨low,high⟩ := inside
  have eq : r.base.toNat + 4*((pc.toNat-r.base.toNat)/4) = pc.toNat := by omega
  refine ⟨⟨(pc.toNat-r.base.toNat)/4,by omega⟩,?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  dsimp only
  rw [Nat.mod_eq_of_lt (by omega : 4*((pc.toNat-r.base.toNat)/4) < 2^64),
    eq,Nat.mod_eq_of_lt pc.isLt]

theorem handler_fetch (lo : r.base.toNat%4 = 0) (len : r.size = 4*n)
    (inside : r.Contains pc) (fetched : prog.fetchMem v pc = some i)
    (classify : ∀ j : Fin n, ∀ op, prog.fetchMem m (r.base+BitVec.ofNat 64 (4*j.val)) = some op →
      handlerOp op = true)
    (stable : ∀ k < 4, v.cells (pc + BitVec.ofNat 64 k) = m.cells (pc + BitVec.ofNat 64 k)) :
    handlerOp i = true := by
  have aligned : pc.toNat%4 = 0 := by
    by_contra bad
    simp [Program.fetchMem,bad] at fetched
  obtain ⟨j,pos⟩ := handler_site len lo aligned inside
  apply classify j
  rw [← pos,Program.fetchMem,← canExec_cells_eq v m pc 4 stable,
    ← read32_of_cells (m := v) (before := m) pc (fun b => stable b b.isLt)]
  exact fetched

theorem observe_pc (s : State) (op : Instr) : (OnMessagePacket.ARM64.observe s op).pc = s.pc := by
  unfold OnMessagePacket.ARM64.observe
  split <;> rfl

theorem observe_handshake (s : State) (op : Instr) :
    OnHandshake.ARM64.observe s op = OnMessagePacket.ARM64.observe s op := by
  unfold OnHandshake.ARM64.observe OnMessagePacket.ARM64.observe
  rfl

end Discv5.OnDatagram.ARM64
