import Proofs.Discv5DeriveKeysRISCV64Limit

namespace Discv5.DeriveKeys.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite PeerPlatform VirtualState SamePermission
  NativeEffects applyPeer applyPeer_sys applyPeer_frame applyPeer_view applyPeer_effects
  frame_widen nativeObservation nativeCopyObservation fetchGranules)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.LoadBE.RISCV64 (Site)

set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

variable {s t u v : CPU} {layout : LinkLayout} {base : Addr}
  {m n out : RegisterMachine} {tick : Nat}

variable {w : World} {env : w.Environment} {xs ys : List (List Access)}

open Discv5.Imported.Secp256k1ECDH.RISCV64 (instructions)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

variable {log : Log} {c : Invocation layout} {secret : ByteArray}
  {piece : Piece} {ev : List Discv5.Copy.RISCV64.Access}

variable {l : Resources layout s} {k : Resources layout t}
  {a b : CPU}

open LeanRV64D.Functions
open Discv5.LoadBE.RISCV64 (Encoding)
private theorem same_native_retirement (m out : Machine) (width : Nat) (op : instruction)
    (meaning : executeSupported op = Discv5.Copy.RISCV64.executeLeaf op)
    (retired : (Discv5.Copy.RISCV64.retireDecoded width op).run m = .ok true out) :
    (retireScalar width op).run m = .ok true out := by
  simp only [retireScalar, Discv5.Copy.RISCV64.retireDecoded, meaning, SailPort.run_bind] at retired ⊢
  cases read : (get_arch_pc ()).run m with
  | error err state =>
    rw [read] at retired
    cases retired
  | ok pc state =>
    simp only [read] at retired ⊢
    cases next : (set_next_pc (pc + BitVec.ofNat 64 width)).run state with
    | error err failed =>
      rw [next] at retired
      cases retired
    | ok _ before =>
      simp only [next] at retired ⊢
      cases response : (Discv5.Copy.RISCV64.executeLeaf op).run before with
      | error err failed =>
        rw [response] at retired
        cases retired
      | ok result after =>
        simp only [response] at retired ⊢
        cases result <;> simp only [SailPort.run_pure, SailPort.run_bind] at retired ⊢
        all_goals first | exact retired | cases retired

theorem retire_copy_site {m out : Machine} {site : Site}
    (member : site ∈ Discv5.Copy.RISCV64.sites)
    (retired : (Discv5.Copy.RISCV64.retireDecoded site.encoding.width site.instr).run m = .ok true out) :
    (retireScalar site.encoding.width site.instr).run m = .ok true out := by
  simp only [Discv5.Copy.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact retired | exact same_native_retirement _ _ _ _ rfl retired

theorem replay_copy_step {m out : Machine} {site : Site}
    (member : site ∈ Discv5.Copy.RISCV64.sites)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (fetched : (fetch ()).run m = .ok site.encoding.fetchResult m)
    (decoded : site.encoding.decode.run m = .ok site.instr m)
    (retired : (Discv5.Copy.RISCV64.retireDecoded site.encoding.width site.instr).run m = .ok true out) :
    stepScalar.run m = .ok (some site.instr) out := by
  have parsed : decodeFetched m site.encoding.fetchResult = some (site.encoding.width, .ok site.instr m) := by
    cases shape : site.encoding <;>
      simpa [shape, Encoding.fetchResult, Encoding.width, Encoding.decode, decodeFetched] using decoded
  apply stepScalar_of_fetch fetched parsed compressed
  exact retire_copy_site member retired


end Discv5.DeriveKeys.RISCV64
