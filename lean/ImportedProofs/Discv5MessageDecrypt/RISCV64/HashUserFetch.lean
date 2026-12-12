import ImportedProofs.Discv5MessageDecrypt.RISCV64.HashUserDecode
import ImportedProofs.Discv5ReseedRISCV64.UserSHAPath
import Proofs.AES128GHASH.RISCV64.ScheduledReplay

namespace Discv5.MessageDecrypt.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Keccak256 (DecodedBytes)
open AES128GHASH.RV64
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 1000000
set_option maxHeartbeats 15000000

private theorem ghash_chunks_packed :
    ∀ chunk ∈ AES128GHASH.RV64.imageBytes, ChunkPacked chunk := by
  have packed : AES128GHASH.RV64.imageBytes.all (fun c =>
      @decide (ChunkPacked c) (by unfold ChunkPacked; infer_instance)) = true := by decide +kernel
  intro c member
  exact @of_decide_eq_true (ChunkPacked c) (by unfold ChunkPacked; infer_instance) (List.all_eq_true.mp packed c member)

private theorem ghash_valid_at {off : Nat} {op : GhashOp}
    (site : DecodedBytes decodeGhash GhashOp.width AES128GHASH.RV64.imageBytes 0 off op) :
    ghashUserValid op = true := by
  have ordinary := linked_site_ordinary site
  cases op with
  | mask => rfl
  | aes op =>
    cases op <;> simp_all [ghashUserValid, GhashOp.ordinary, Crypto.AES128CTR.RISCV64.validAES]

theorem ghash_fetched_in_user_mode {layout : TranslatedMemory} {base : Addr} {s : CPU}
    {m : RegisterMachine} {op : GhashOp}
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (nextProfile : UserDecodeProfile (setNextPC m (s.advance op.width).pc))
    (fetchAuthority : FetchAuthority layout m s)
    (data : VirtualData layout (setNextPC m (s.advance op.width).pc) s)
    (code : loaded base s) (fetched : fetch base s = some op)
    (even : s.pc.toNat % 2 = 0) (executable : s.mem.canExec s.pc 4 = true)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true) :
    ∃ ast out, stepScalar.run m = .ok (some ast) out ∧ ghashUserProject (op.width, ast) = some op ∧
      VirtualState layout out (op.step s) ∧ SystemRegistersAgree m out ∧
      RAMFrame layout.owned m out ∧ NativeEffects m out := by
  obtain ⟨off, pc, ⟨site⟩⟩ := fetch_site code fetched
  have member : site.bytes ∈ AES128GHASH.RV64.imageBytes := (congrArg (site.bytes ∈ ·) site.partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  have certificate := hashUserDecoder m profile _ (DecodedBytes.live_chunk site code).1
  obtain ⟨ast, decode, projected⟩ := certified_packed_chunk_fetched site code pc
    (ghash_chunks_packed _ member) certificate
  have compressed := run_currentlyEnabled_zca m profile.misa
  have actualFetch := fetchVirtual layout m s view compressed fetchAuthority (halfwordAddress s.pc even) executable
  obtain ⟨out, step, next, system, frame, effects⟩ :=
    ghash_projected_virtual view even (ghash_valid_at site) nextProfile data (List.all_eq_true.mp allowed) projected
  exact ⟨ast, out, stepScalar_of_fetch actualFetch decode compressed step, projected, next, system, frame, effects⟩

#print axioms ghash_fetched_in_user_mode
end Discv5.MessageDecrypt.RISCV64
