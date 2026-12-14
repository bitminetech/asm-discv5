import ImportedProofs.Discv5ENRDecode.X86LeafSchedule
import ImportedProofs.Discv5ENRDecode.X86ZeroOverlay

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Crypto.Baseline (BorrowScope KeepsBorrowed)
open Crypto.X86_64 (Environment)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

namespace Fill
open Discv5.Zero.X86_64 (Retires Entry Granted Completed fetch observe offsets memoryImage instructions
  image continuation)
open private Discv5.Zero.X86_64.decode_member from Proofs.Discv5ZeroX86_64

abbrev watch (i : Instr) (s : Cpu) := observe s i

variable {outer : BorrowScope} {s t : Cpu} {events : List Discv5.Zero.X86_64.Observation}

theorem lift {base stop : Val}
    (run : Retires base stop s events t)
    (code : ∀ i < image.length, outer.protected (base + BitVec.ofNat 64 i))
    (read : ∀ e ∈ events, ∀ p n, e.read = some (p, n) → ∀ i < n,
      outer.protected (p + BitVec.ofNat 64 i))
    (env : Environment outer) : LiftLeaf fetch watch env base s events t := by
  induction run with
  | done => exact .done
  | @next s t i tail live running fetched _ ih =>
    have member : i ∈ instructions := by
      dsimp only [fetch] at fetched
      split at fetched
      · exact Discv5.Zero.X86_64.decode_member fetched
      · contradiction
    refine LiftLeaf.step live fetched ?_ ?_ (fun _ held => zero_step member live
      (read _ List.mem_cons_self) held)
      (ih (fun e h => read e (List.mem_cons_of_mem _ h)))
    · intro m same
      have eq : memoryImage base m = memoryImage base s.mem := by
        apply List.map_congr_left
        intro j mem
        rw [same _ (code j (List.mem_range.mp mem))]
      simp only [fetch, eq]
    · intro m
      unfold watch observe
      split <;> rfl

theorem schedule {a : Authority} (grant : ScopedAuthority outer a)
    (entry : Entry (clearGrants a) s) (run : Completed s t events)
    (access : ∀ e ∈ events, Granted (clearGrants a) s e)
    (env : Environment outer) : LiftLeaf fetch watch env s.rip s events t := by
  refine lift run.1 ?_ ?_ env
  · intro i bound
    exact grant.exec _ (entry.codeGranted _ (Discv5.Bucket.X86_64.offset_in entry.codeValid bound)).1
  · intro e mem p n read i hi
    exact grant.read _ ((access e mem).2.1 p n read |>.2.2 i hi).2

end Fill

end Discv5.ENRDecode.X86_64
