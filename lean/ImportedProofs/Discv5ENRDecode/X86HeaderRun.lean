import ImportedProofs.Discv5ENRDecode.X86HeaderEntry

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

open Discv5.Baseline (Region)
open Discv5.Copy.X86_64 (Observation readBytes)
open Crypto.X86_64 (Event)
open EthLib.Networking.Enr (Enr)

variable {sig : Record} {src dst : Val} {events : List Observation} {record : Enr} {point : ByteArray}

open Discv5.Bucket.X86_64 (offset_in)
open Discv5.RLPHeader.X86_64 (Access Entry ImageLoaded continuation code output result returnSlot)
open Discv5.RLPHeader (ValidBase reference_bound ethlibReference ethlibReference_eq)
variable {obs : List Access}

open Discv5.RLPHeader.X86_64 (Completed Granted protectedState writeBytes)
open EthLib.Serialization.Rlp (lengthPrefix)
def contentHeader (wire : ByteArray) (rows : Array Record) :=
  ethlibReference (BitVec.ofNat 64 (contentSize wire rows)) 192#64

structure HeaderRun (base : Val) (layout : LinkLayout) (a : Authority) (s t u : Cpu)
    (wire : ByteArray) (rows : Array Record) (obs : List Access) : Prop where
  call : LinkedReplay (family base layout) a t (edgeTrace .header layout t) (headerChild base layout t)
  entry : Entry (headerGrants a) (headerChild base layout t)
  completed : Completed (headerChild base layout t) u obs
  grants : ∀ ev ∈ obs, Granted (headerGrants a) (headerChild base layout t) ev
  bound : obs.length ≤ 67
  pc : u.rip = base + 1066#64
  sp : u.regs.rsp = t.regs.rsp
  live : u.ms = none
  kept : protectedState (headerChild base layout t) = protectedState u
  mem : u.mem = writeBytes (headerChild base layout t).mem (contentPtr s) (contentHeader wire rows)
  endPtr : u.regs.rax = contentPtr s + BitVec.ofNat 64 (contentHeader wire rows).length
  outside : ∀ q, ¬(Region.mk (contentPtr s) (contentHeader wire rows).length).Contains q →
    u.mem.read q = (headerChild base layout t).mem.read q

theorem HeaderMapping.invoke (m : HeaderMapping base layout a s)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (r : ParseRegisters s t) (pc : t.rip = base + 1061#64)
    (w : WorkBuffer base a s off wire) (ready : ContentReady s t wire rows)
    (image : loaded headerImage (headerBase base) t) :
    ∃ u obs, HeaderRun base layout a s t u wire rows obs := by
  let c := headerChild base layout t
  have entry := m.entry ctx img r pc w ready image
  have proof := _root_.X86_64.discv5_rlp_header.equal
  obtain ⟨u, obs, run, bound, _⟩ := proof.termination _ _ entry
  obtain ⟨back, sp, live, saved⟩ := proof.abi _ _ _ _ entry run
  obtain ⟨grants, outside⟩ := proof.memorySafety _ _ _ _ entry run
  obtain ⟨mem, finish⟩ := proof.reference _ _ _ _ entry run
  have len : c.regs.rsi = BitVec.ofNat 64 (contentSize wire rows) := ready.size
  have tag : c.regs.rdx = 192#64 := ready.tag
  have dst : c.regs.rdi = contentPtr s := ready.destination
  have header : ethlibReference c.regs.rsi c.regs.rdx = contentHeader wire rows := by
    rw [len, tag]; rfl
  have written : output c = ⟨contentPtr s, (contentHeader wire rows).length⟩ := by
    rw [output, result, dst, ← header, ethlibReference_eq _ _ entry.validTag]
  rw [written, header] at mem finish
  rw [written] at outside
  refine ⟨u, obs, m.enter ctx img r pc, entry, run, grants, bound,
    back.trans (Edge.header.link base layout t), ?_, live, saved, mem, finish, outside⟩
  rw [sp]
  exact BitVec.sub_add_cancel _ _

end Discv5.ENRDecode.X86_64
