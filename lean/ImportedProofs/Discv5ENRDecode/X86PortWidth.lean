import ImportedProofs.Discv5ENRDecode.X86PortLeading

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

open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000


variable {key value : Record}

def portWidth (t : Cpu) (delta : Val) (n : Nat) := checkSize t .r9 2 .a delta n

theorem port_width {len : Nat} (delta : Val) (n : Nat)
    (small : len ≤ 300) (size : t.regs.get .r9 = BitVec.ofNat 64 len) :
    (portWidth t delta n).rip = if 2 < len then t.rip + 4#64 + BitVec.ofNat 64 n + delta
      else t.rip + 4#64 + BitVec.ofNat 64 n := by
  simp only [portWidth, checkSize, jumped, compared, cmp_a, size, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : len < 2^64)]

def canonicalPort (wire : ByteArray) (value : Record) := value.length ≤ 2 ∧ leadingValid wire value

def portArgs (t : Cpu) := copyReg (copyReg t .rdi .r8) .rsi .r9

theorem run_port_args (r : ScanState s t a off wire rows) :
    Run a t [⟨.mov .q (.reg .rdi) (.reg .r8), 3⟩, ⟨.mov .q (.reg .rsi) (.reg .r9), 3⟩] (portArgs t) ∧ ScanState s (portArgs t) a off wire rows :=
  ⟨(run_copyReg a t .rdi .r8 r.regs.live).append (run_copyReg a _ .rsi .r9 r.regs.live),
    ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩⟩

end Discv5.ENRDecode.X86_64
