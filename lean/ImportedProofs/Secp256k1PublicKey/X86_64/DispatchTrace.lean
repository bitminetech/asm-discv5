import ImportedProofs.Secp256k1PublicKey.X86_64.Dispatch

namespace Discv5.Imported.Secp256k1PublicKey.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append)

structure PublicEntry (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  input : s.regs.get .rdi = t.regs.get .rdi
  output : s.regs.get .rsi = t.regs.get .rsi
  link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)

theorem dispatch_public {s t : Cpu} (same : PublicEntry s t) (ls : s.ms = none) (lt : t.ms = none) :
    publicEvents dispatchCode s = publicEvents dispatchCode t := by
  have enS := enter_effect s ls
  have enT := enter_effect t lt
  have openPC : (entered s).rip = (entered t).rip :=
    enS.pc.trans ((congrArg (· + 23#64) same.pc).trans enT.pc.symm)
  have openInput : (entered s).regs.get .rbx = (entered t).regs.get .rbx :=
    enS.scalar.trans (same.input.trans enT.scalar.symm)
  have es := enS.live.trans ls
  have et := enT.live.trans lt
  have rs := read_scalar (entered s) es
  have rt := read_scalar (entered t) et
  have readPC : (readKey s).rip = (readKey t).rip :=
    rs.pc.trans ((congrArg (· + 27#64) openPC).trans rt.pc.symm)
  have rsLive := rs.live.trans es
  have rtLive := rt.live.trans et
  have os := order_address (readKey s) rsLive
  have ot := order_address (readKey t) rtLive
  have cmpPC : (atCompare s).rip = (atCompare t).rip :=
    os.pc.trans ((congrArg (· + 7#64) readPC).trans ot.pc.symm)
  have pool : (atCompare s).regs.get .rdx = (atCompare t).regs.get .rdx :=
    os.table.trans ((congrArg (· + 0x24de#64) readPC).trans ot.table.symm)
  have leaTrace : publicEvents [orderAddress] (readKey s) = publicEvents [orderAddress] (readKey t) := by
    change [((readKey s).rip, _, [])] = [((readKey t).rip, _, [])]
    rw [readPC]
  have last := validation_public cmpPC pool (os.live.trans rsLive) (ot.live.trans rtLive)
  have code : dispatchCode = ((enter ++ readScalar) ++ [orderAddress]) ++ (compareModulus ++ gateCode) := by
    simp [dispatchCode, List.append_assoc]
  rw [code]
  rw [publicEvents_append ((enter ++ readScalar) ++ [orderAddress]), publicEvents_append ((enter ++ readScalar) ++ [orderAddress])]
  rw [publicEvents_append (enter ++ readScalar), publicEvents_append (enter ++ readScalar)]
  rw [publicEvents_append enter, publicEvents_append enter]
  simp only [execute_append]
  change ((publicEvents enter s ++ publicEvents readScalar (entered s)) ++ publicEvents [orderAddress] (readKey s)) ++
    publicEvents (compareModulus ++ gateCode) (atCompare s) =
    ((publicEvents enter t ++ publicEvents readScalar (entered t)) ++ publicEvents [orderAddress] (readKey t)) ++
      publicEvents (compareModulus ++ gateCode) (atCompare t)
  rw [enter_public same.pc same.stack ls lt, read_scalar_public openPC openInput es et, leaTrace, last]

end Discv5.Imported.Secp256k1PublicKey.X86_64
