import ImportedProofs.Discv5ENRDecode.X86LoadOverlay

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

namespace ReadBigEndian
open Discv5.LoadBE.X86_64 (Access Retires Entry Granted Completed fetch observe memoryImage byteImage)

variable {outer : BorrowScope} {s t : Cpu} {events : List Access}

theorem lift {base : Val} (run : Retires base s events t)
    (code : ∀ i < byteImage.length, outer.protected (base + BitVec.ofNat 64 i))
    (read : ∀ e ∈ events, ∀ p n, e.2 = some (p, n) → ∀ i < n,
      outer.protected (p + BitVec.ofNat 64 i))
    (env : Environment outer) : LiftLeaf fetch observe env base s events t := by
  induction run with
  | done => exact .done
  | @next s out tail i live fetched member memory _ ih =>
    refine LiftLeaf.step live fetched ?_ ?_ (fun _ held => load_step member live
      (read _ List.mem_cons_self) held)
      (ih (fun e h => read e (List.mem_cons_of_mem _ h)))
    · intro m same
      have eq : memoryImage base m = memoryImage base s.mem := by
        apply List.map_congr_left
        intro j mem
        rw [same _ (code j (List.mem_range.mp mem))]
      simp only [fetch, eq]
    · intro m
      unfold observe
      split <;> rfl

theorem schedule {a : Authority} {n : Nat} (grant : ScopedAuthority outer a)
    (entry : Entry (loadGrants a) s n) (run : Completed s t events)
    (access : ∀ e ∈ events, Granted (loadGrants a) s n e)
    (env : Environment outer) : LiftLeaf fetch observe env s.rip s events t := by
  refine lift run.1 ?_ ?_ env
  · intro i bound
    exact grant.exec _ (entry.executable _ (Discv5.Bucket.X86_64.offset_in entry.codeExtent bound))
  · intro e mem p width read i hi
    rcases (access e mem).2 p width read with ⟨rfl, _, byte⟩ | ⟨rfl, _, stack⟩
    · have zero : i = 0 := by omega
      subst i
      rw [BitVec.add_zero]
      exact grant.read _ byte
    · exact grant.read _ (stack i hi).2

end ReadBigEndian

end Discv5.ENRDecode.X86_64
