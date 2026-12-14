import ImportedProofs.Discv5ENRDecode.X86Observation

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

open Rlp.Reference (Record recordAt)
open Portable (wireRowBytes)
open EthLib.Networking.Enr (KEY_ID KEY_IP KEY_IP6 KEY_UDP KEY_UDP6)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {i n extent : Nat} {v : Cpu} {key value : Record}

open Rlp.Reference (WellFormed)

variable {prev : Option Record} {flags : Val}

open Discv5.Bucket.X86_64 (offset_in read_written_byte read_write_word)
open Discv5.Copy.X86_64 (readBytes)
open Portable (PairOutputRows pairRowWords SpanWords rowValueFields truncateWord)
open EthLib.Networking.Enr (Enr)
open EthLib.Serialization.Rlp (Item)

variable {m m' last : Mem} {j k width : Nat} {ptr : Val} {pairs : List (ByteArray × Item)}

variable {base : Val} {layout : LinkLayout} {a : Authority} {mask : Val}

variable {record : Enr} {point : ByteArray} {bytes : List UInt8}

open EthLib.Networking.Enr (keyLt)

variable {prior : EndpointBytes} {slot : EndpointSlot} {item : Item}

variable {events : List Discv5.Zero.X86_64.Observation}
  {len : 0 < wire.size ∧ wire.size ≤ 300} {trace : List Rlp.Baseline.Event}
  {sha keccak : Val} {sw kw : UInt32} {pointAuth verifyAuth : Authority}
  {z : Cpu} {capacity : Nat}

open Crypto.X86_64 (Event platformState)
variable {ops : List Event}

open Crypto.Baseline (BorrowScope AccessEvent CallAccess DataRace)
open Crypto.X86_64 (ReportedAccess)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
variable {outer : BorrowScope} {e : Edge}

open Discv5.LoadBE.X86_64 (instructionSites)

theorem load_site_width {x y : Nat × Instr} (hx : x ∈ instructionSites) (hy : y ∈ instructionSites)
    (same : BitVec.ofNat 64 x.1 = BitVec.ofNat 64 y.1) : x.2.len = y.2.len := by
  have test : instructionSites.all (fun r => instructionSites.all fun z =>
      decide (BitVec.ofNat 64 r.1 = BitVec.ofNat 64 z.1 → r.2.len = z.2.len)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp test x hx) y hy) same

theorem load_safe {loads : List Discv5.LoadBE.X86_64.Access}
    (grant : ScopedAuthority outer a)
    (run : Loaded base layout a e t u n loads) :
    Safe outer (loads.map (Observation.load (e.enter layout base t).rip)) := by
  intro op member
  obtain ⟨event, hit, rfl⟩ := List.mem_map.mp member
  obtain ⟨⟨site, found, pc, exec⟩, read⟩ := run.granted event hit
  refine ⟨?_, fun _ h => False.elim h, fun _ h => h, fun _ h => h⟩
  rintro p (⟨used, present, ip, i, hi, rfl⟩ | ⟨addr, width, eq, i, hi, rfl⟩)
  · have same : BitVec.ofNat 64 used.1 = BitVec.ofNat 64 site.1 :=
      by have equal := ip.symm.trans pc; bv_omega
    rw [load_site_width present found same] at hi
    exact grant.exec _ (exec i hi).2
  · rcases read addr width eq with ⟨rfl, _, byte⟩ | ⟨rfl, _, stack⟩
    · have zero : i = 0 := by omega
      subst i
      rw [BitVec.add_zero]
      exact grant.read _ byte
    · exact grant.read _ (stack i hi).2

end Discv5.ENRDecode.X86_64
