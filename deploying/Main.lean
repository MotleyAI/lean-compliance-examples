import ComplianceDeploy

/-! Line-delimited JSON over stdio: one request per line in, one reply per line out. -/

partial def serve (stdin stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return  -- end of input
  let req := line.trimAscii.toString
  unless req.isEmpty do
    stdout.putStrLn (ComplianceDeploy.handle req)
    stdout.flush
  serve stdin stdout

def main : IO Unit := do
  serve (← IO.getStdin) (← IO.getStdout)
